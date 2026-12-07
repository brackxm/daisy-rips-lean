/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GInvariant
import DaisyRips.Matroid.CyclicFlats

/-!
# Deletion–contraction for chain Tutte polynomials

Split a weak chain at the first position containing the chosen ground
element. The earlier positions use deletion ranks and the later positions
use contraction ranks. This is the split of Wakefield, *Chain Tutte
Polynomials*, Definition 2 and Theorem 3.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def insertChainSuffix {α : Type*} {k : ℕ} (e : α) (t : Fin (k + 1))
    (B : Fin k → Finset α) (i : Fin k) : Finset α :=
  if t.val ≤ i.val then insert e (B i) else B i

private theorem exists_chainMem_iff {α : Type*} {k : ℕ} {A : Fin k → Finset α}
    (hA : Monotone A) (e : α) :
    ∃ t : Fin (k + 1), ∀ i : Fin k, e ∈ A i ↔ t.val ≤ i.val := by
  let S : Finset (Fin (k + 1)) :=
    univ.filter fun t => ∀ i : Fin k, t.val = i.val → e ∈ A i
  have hn : S.Nonempty := by
    refine ⟨Fin.last k, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro i hi
    have := i.isLt
    simp only [Fin.val_last] at hi
    omega
  let t := S.min' hn
  refine ⟨t, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    apply S.min'_le i.castSucc
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    have hji : j = i := Fin.ext hj.symm
    exact hji ▸ hi
  · intro hi
    let j : Fin k := ⟨t.val, hi.trans_lt i.isLt⟩
    have hj : e ∈ A j := (mem_filter.mp (S.min'_mem hn)).2 j rfl
    exact hA (show j ≤ i from hi) hj

/-- Deleting a fixed element at every position identifies weak chains with
a weak chain of the deletion together with the element's first position.
The last split index represents a chain that never contains the element. -/
theorem sum_matroidWeakChains_delete_insert {α V : Type*} [Fintype α] [AddCommMonoid V]
    (M : Matroid α) (e : α) (he : e ∈ M.E) (k : ℕ) (f : (Fin k → Finset α) → V) :
    (∑ A ∈ matroidWeakChains M k, f A) =
      ∑ t : Fin (k + 1), ∑ B ∈ matroidWeakChains (M ＼ {e}) k,
        f (fun i => if t.val ≤ i.val then insert e (B i) else B i) := by
  change _ = ∑ t : Fin (k + 1), ∑ B ∈ matroidWeakChains (M ＼ {e}) k,
    f (insertChainSuffix e t B)
  have heM : e ∈ M.E.toFinset := Set.mem_toFinset.mpr he
  have hsub {B : Fin k → Finset α} (hB : B ∈ matroidWeakChains (M ＼ {e}) k)
      (i : Fin k) : B i ⊆ M.E.toFinset \ {e} := by
    have h := (mem_filter.mp hB).2.2 i
    rwa [matroidDeleteElem_groundFinset] at h
  have hnot {B : Fin k → Finset α} (hB : B ∈ matroidWeakChains (M ＼ {e}) k)
      (i : Fin k) : e ∉ B i := by
    intro hi
    simpa using (mem_sdiff.mp (hsub hB i hi)).2
  have herase {B : Fin k → Finset α} (hB : B ∈ matroidWeakChains (M ＼ {e}) k)
      (t : Fin (k + 1)) (i : Fin k) : (insertChainSuffix e t B i).erase e = B i := by
    by_cases h : t.val ≤ i.val <;> simp [insertChainSuffix, h, hnot hB i]
  have hmem {B : Fin k → Finset α} (hB : B ∈ matroidWeakChains (M ＼ {e}) k)
      (t : Fin (k + 1)) (i : Fin k) : e ∈ insertChainSuffix e t B i ↔ t.val ≤ i.val := by
    by_cases h : t.val ≤ i.val <;> simp [insertChainSuffix, h, hnot hB i]
  rw [← Finset.sum_product Finset.univ (matroidWeakChains (M ＼ {e}) k)
    (fun p : Fin (k + 1) × (Fin k → Finset α) => f (insertChainSuffix e p.1 p.2))]
  symm
  apply Finset.sum_bij (fun p _ => insertChainSuffix e p.1 p.2)
  · intro p hp
    obtain ⟨t, B⟩ := p
    have hB := (mem_product.mp hp).2
    have hm := (mem_filter.mp hB).2.1
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      by_cases hj : t.val ≤ j.val
      · by_cases hi : t.val ≤ i.val
        · simpa only [insertChainSuffix, ite_eq_left hi, ite_eq_left hj] using
            Finset.insert_subset_insert e (hm hij)
        · simpa only [insertChainSuffix, ite_eq_right hi, ite_eq_left hj] using
            (hm hij).trans (Finset.subset_insert e (B j))
      · have hi : ¬ t.val ≤ i.val := fun h => hj (h.trans hij)
        simpa only [insertChainSuffix, ite_eq_right hi, ite_eq_right hj] using hm hij
    · intro i
      have h := (hsub hB i).trans Finset.sdiff_subset
      by_cases hi : t.val ≤ i.val
      · simpa only [insertChainSuffix, ite_eq_left hi] using Finset.insert_subset_iff.mpr ⟨heM, h⟩
      · simpa only [insertChainSuffix, ite_eq_right hi] using h
  · rintro ⟨t, B⟩ hp ⟨u, C⟩ hq h
    have hB : B ∈ matroidWeakChains (M ＼ {e}) k := (mem_product.mp hp).2
    have hC : C ∈ matroidWeakChains (M ＼ {e}) k := (mem_product.mp hq).2
    change insertChainSuffix e t B = insertChainSuffix e u C at h
    have hBC : B = C := by
      funext i
      rw [← herase hB t i, ← herase hC u i, congrFun h i]
    have htu (i : Fin k) : t.val ≤ i.val ↔ u.val ≤ i.val := by
      rw [← hmem hB t i, ← hmem hC u i, congrFun h i]
    have ht : t.val ≤ u.val := by
      by_contra! hlt
      have huk : u.val < k := by have := t.isLt; omega
      exact (Nat.not_le_of_lt hlt) ((htu ⟨u.val, huk⟩).mpr le_rfl)
    have hu : u.val ≤ t.val := by
      by_contra! hlt
      have htk : t.val < k := by have := u.isLt; omega
      exact (Nat.not_le_of_lt hlt) ((htu ⟨t.val, htk⟩).mp le_rfl)
    exact Prod.ext (Fin.ext (le_antisymm ht hu)) hBC
  · intro A hA
    obtain ⟨hm, hg⟩ := (mem_filter.mp hA).2
    obtain ⟨t, ht⟩ := exists_chainMem_iff hm e
    let B (i : Fin k) := (A i).erase e
    refine ⟨(t, B), mem_product.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro i j hij a ha
        obtain ⟨hae, hai⟩ := mem_erase.mp ha
        exact mem_erase.mpr ⟨hae, hm hij hai⟩
      · intro i a ha
        rw [matroidDeleteElem_groundFinset]
        obtain ⟨hae, hai⟩ := mem_erase.mp ha
        exact mem_sdiff.mpr ⟨hg i hai, fun h => hae (mem_singleton.mp h)⟩
    · funext i
      by_cases hi : t.val ≤ i.val
      · simpa only [insertChainSuffix, ite_eq_left hi, B] using Finset.insert_erase ((ht i).mpr hi)
      · simpa only [insertChainSuffix, ite_eq_right hi, B] using Finset.erase_eq_of_notMem (mt (ht i).mp hi)
  · intros
    rfl

/-- A Tutte subset term in the variables for one position of a chain. -/
def matroidChainTutteSubsetTerm {α : Type*} {k : ℕ} (M : Matroid α)
    (i : Fin k) (B : Finset α) : MvPolynomial (Fin k × Bool) ℤ :=
  MvPolynomial.rename (fun b => (i, b)) (matroidTutteSubsetTerm M B)

private theorem matroidChainTutteSubsetTerm_eq {α : Type*} {k : ℕ} (M : Matroid α)
    (i : Fin k) (B : Finset α) :
    matroidChainTutteSubsetTerm M i B =
      (MvPolynomial.X (i, false) - 1) ^ (M.eRank.toNat - matroidFinsetRank M B) *
        (MvPolynomial.X (i, true) - 1) ^ (B.card - matroidFinsetRank M B) := by
  simp [matroidChainTutteSubsetTerm, matroidTutteSubsetTerm]

private theorem chainTutte_eq_sum_terms {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    matroidChainTutte M k = ∑ A ∈ matroidWeakChains M k, ∏ i : Fin k, matroidChainTutteSubsetTerm M i (A i) := by
  simp only [matroidChainTutteSubsetTerm_eq, matroidChainTutte_eq_weakChain_sum]

/-- The split chain Tutte summand at the cut `t`, with deletion on positions
strictly below `t` and contraction on positions at or above `t`.
The rank-loss factors also allow the chosen element to be a loop or coloop. -/
def matroidSplitChainTutte {α : Type*} [Fintype α] (M : Matroid α)
    (e : α) {k : ℕ} (t : Fin (k + 1)) : MvPolynomial (Fin k × Bool) ℤ :=
  ∑ B ∈ matroidWeakChains (M ＼ {e}) k, ∏ i : Fin k,
    if t.val ≤ i.val then
      (MvPolynomial.X (i, true) - 1) ^ (1 - matroidFinsetRank M {e}) *
        matroidChainTutteSubsetTerm (M ／ {e}) i (B i)
    else
      (MvPolynomial.X (i, false) - 1) ^ (M.eRank.toNat - (M ＼ {e}).eRank.toNat) *
        matroidChainTutteSubsetTerm (M ＼ {e}) i (B i)

/-- The chain Tutte polynomial is the sum of its split polynomials for any
element of the ground set, with rank losses included in each term. -/
theorem matroidChainTutte_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E) (k : ℕ) :
    matroidChainTutte M k = ∑ t : Fin (k + 1), matroidSplitChainTutte M e t := by
  rw [chainTutte_eq_sum_terms, sum_matroidWeakChains_delete_insert M e he]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.prod_congr rfl
  intro i _
  have hsub := (mem_filter.mp hB).2.2 i
  rw [matroidDeleteElem_groundFinset] at hsub
  change matroidChainTutteSubsetTerm M i (if t.val ≤ i.val then insert e (B i) else B i) = _
  split_ifs with h
  · simpa [matroidChainTutteSubsetTerm] using congrArg (MvPolynomial.rename (fun b : Bool => (i, b)))
      (matroidTutteSubsetTerm_insert_contractElem M e he (B i) hsub)
  · simpa [matroidChainTutteSubsetTerm] using congrArg (MvPolynomial.rename (fun b : Bool => (i, b)))
      (matroidTutteSubsetTerm_deleteElem M e (B i) hsub)

/-- The first cut, where the element belongs to every set, is the contraction
term for a nonloop. -/
theorem matroidSplitChainTutte_zero {α : Type*} [Fintype α] (M : Matroid α)
    (e : α) (he : M.IsNonloop e) (k : ℕ) :
    matroidSplitChainTutte M e (0 : Fin (k + 1)) = matroidChainTutte (M ／ {e}) k := by
  rw [matroidSplitChainTutte, chainTutte_eq_sum_terms, matroidFinsetRank_singleton_of_isNonloop M e he]
  have hE : matroidWeakChains (M ＼ {e}) k = matroidWeakChains (M ／ {e}) k := by
    simp only [matroidWeakChains, matroidDeleteElem_groundFinset, matroidContractElem_groundFinset]
  rw [hE]
  simp

/-- The last cut, where the element belongs to no set, is the deletion
term for a noncoloop. -/
theorem matroidSplitChainTutte_last {α : Type*} [Fintype α] (M : Matroid α)
    (e : α) (he : ¬ M.IsColoop e) (k : ℕ) :
    matroidSplitChainTutte M e (Fin.last k) = matroidChainTutte (M ＼ {e}) k := by
  rw [matroidSplitChainTutte, chainTutte_eq_sum_terms, matroidRank_deleteElem_of_not_isColoop M e he]
  have hi (i : Fin k) : ¬ (Fin.last k).val ≤ i.val := Nat.not_le_of_lt i.isLt
  simp only [hi, ite_false, Nat.sub_self, pow_zero, one_mul]

/-- At positive order, an ordinary element gives the two minor polynomials
and a sum over the interior cuts. At order one that sum is empty. -/
theorem matroidChainTutte_delete_add_contract_add_split {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (hn : M.IsNonloop e) (hc : ¬ M.IsColoop e) (k : ℕ) :
    matroidChainTutte M (k + 1) =
      matroidChainTutte (M ＼ {e}) (k + 1) + matroidChainTutte (M ／ {e}) (k + 1) +
        ∑ t : Fin k, matroidSplitChainTutte M e t.succ.castSucc := by
  rw [matroidChainTutte_delete_contraction M e hn.mem_ground, Fin.sum_univ_succ,
    matroidSplitChainTutte_zero M e hn, Fin.sum_univ_castSucc]
  have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
  have hsucc (i : Fin k) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [hlast, hsucc, matroidSplitChainTutte_last M e hc]
  ac_rfl

private theorem matroidSplitChainTutte_eq_factor_of_contract_eq_delete {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (hcd : M ／ {e} = M ＼ {e}) {k : ℕ} (t : Fin (k + 1)) :
    matroidSplitChainTutte M e t =
      (∏ i : Fin k, if t.val ≤ i.val then
        (MvPolynomial.X (i, true) - 1) ^ (1 - matroidFinsetRank M {e})
        else (MvPolynomial.X (i, false) - 1) ^ (M.eRank.toNat - (M ＼ {e}).eRank.toNat)) *
          matroidChainTutte (M ＼ {e}) k := by
  rw [matroidSplitChainTutte, hcd, chainTutte_eq_sum_terms, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> rfl

/-- A loop contributes one suffix factor for each possible cut. -/
theorem matroidChainTutte_delete_loop {α : Type*} [Fintype α] (M : Matroid α)
    (e : α) (he : M.IsLoop e) (k : ℕ) :
    matroidChainTutte M k =
      (∑ t : Fin (k + 1), ∏ i : Fin k,
        if t.val ≤ i.val then MvPolynomial.X (i, true) - 1 else 1) *
          matroidChainTutte (M ＼ {e}) k := by
  have hcd := M.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr he)
  rw [matroidChainTutte_delete_contraction M e he.mem_ground, Finset.sum_mul]
  simp only [matroidSplitChainTutte_eq_factor_of_contract_eq_delete M e hcd,
    matroidFinsetRank_singleton_of_isLoop M e he,
    matroidRank_deleteElem_of_not_isColoop M e he.not_isColoop,
    Nat.sub_self, Nat.sub_zero, pow_zero, pow_one]

/-- A coloop contributes one prefix factor for each possible cut. -/
theorem matroidChainTutte_contract_coloop {α : Type*} [Fintype α] (M : Matroid α)
    (e : α) (he : M.IsColoop e) (k : ℕ) :
    matroidChainTutte M k =
      (∑ t : Fin (k + 1), ∏ i : Fin k,
        if t.val ≤ i.val then 1 else MvPolynomial.X (i, false) - 1) *
          matroidChainTutte (M ／ {e}) k := by
  have hcd := M.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he)
  have hr := matroidRank_contractElem_add_singleton M e he.mem_ground
  have hr₁ := matroidFinsetRank_singleton_of_isNonloop M e he.isNonloop
  rw [hcd, hr₁] at hr
  have hd : M.eRank.toNat - (M ＼ {e}).eRank.toNat = 1 := by omega
  rw [matroidChainTutte_delete_contraction M e he.mem_ground, Finset.sum_mul, hcd]
  simp only [matroidSplitChainTutte_eq_factor_of_contract_eq_delete M e hcd,
    hr₁, hd, Nat.sub_self, pow_zero, pow_one]

/-- The empty matroid has a single weak chain at every order. -/
theorem matroidChainTutte_empty_ground {α : Type*} [Fintype α] (M : Matroid α)
    (hM : M.E = ∅) (k : ℕ) : matroidChainTutte M k = 1 := by
  have hE : M.E.toFinset = ∅ := by simp [hM]
  have hchain : matroidWeakChains M k = {fun _ => ∅} := by
    ext A
    simp only [matroidWeakChains, hE, mem_filter, mem_univ, true_and, Finset.subset_empty, mem_singleton]
    exact ⟨fun h => funext h.2, fun h => h.symm ▸ ⟨monotone_const, fun _ => rfl⟩⟩
  have hR : matroidFinsetRank M ∅ = 0 :=
    Nat.eq_zero_of_le_zero (by simpa only [Finset.card_empty] using matroidFinsetRank_le_card M ∅)
  have hr : M.eRank.toNat = 0 := by rw [← matroidFinsetRank_ground M, hE, hR]
  simp [chainTutte_eq_sum_terms, hchain, matroidChainTutteSubsetTerm_eq, hr, hR]

/-- The loop factor equals the chain Tutte polynomial of a single loop. -/
theorem matroidChainTutte_delete_loop_mul_singleton {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (e : α) (he : M.IsLoop e) (L : Matroid β)
    (a : β) (hL : L.E = {a}) (ha : L.IsLoop a) (k : ℕ) :
    matroidChainTutte M k = matroidChainTutte L k * matroidChainTutte (M ＼ {e}) k := by
  have h := matroidChainTutte_delete_loop L a ha k
  rw [matroidChainTutte_empty_ground (L ＼ {a}) (by rw [Matroid.delete_ground, hL, Set.sdiff_self]) k, mul_one] at h
  rw [h, matroidChainTutte_delete_loop M e he]

/-- The coloop factor equals the chain Tutte polynomial of a single coloop. -/
theorem matroidChainTutte_contract_coloop_mul_singleton {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (e : α) (he : M.IsColoop e) (C : Matroid β)
    (a : β) (hC : C.E = {a}) (ha : C.IsColoop a) (k : ℕ) :
    matroidChainTutte M k = matroidChainTutte C k * matroidChainTutte (M ／ {e}) k := by
  have h := matroidChainTutte_contract_coloop C a ha k
  rw [matroidChainTutte_empty_ground (C ／ {a}) (by rw [Matroid.contract_ground, hC, Set.sdiff_self]) k, mul_one] at h
  rw [h, matroidChainTutte_contract_coloop M e he]

private def appendChainAt {α : Type*} {j l : ℕ} (S : Finset α)
    (A : Fin j → Finset α) (B : Fin l → Finset α) :
    Fin (j + (l + 1)) → Finset α :=
  Fin.append A (Fin.cons S (fun i => S ∪ B i))

private theorem contract_ground_toFinset {α : Type*} [Fintype α] (M : Matroid α) (S : Finset α) :
    (M ／ (S : Set α)).E.toFinset = M.E.toFinset \ S := by
  rw [Matroid.contract_ground, Set.toFinset_sdiff, Finset.toFinset_coe]

private theorem restrict_ground_toFinset {α : Type*} [Fintype α] (M : Matroid α) (S : Finset α) :
    (M ↾ (S : Set α)).E.toFinset = S := by
  rw [Matroid.restrict_ground_eq, Finset.toFinset_coe]

private theorem sum_weakChains_at {α V : Type*} [Fintype α] [AddCommMonoid V]
    (M : Matroid α) (j l : ℕ) (f : (Fin (j + (l + 1)) → Finset α) → V) :
    (∑ A ∈ matroidWeakChains M (j + (l + 1)), f A) =
      ∑ S ∈ M.E.toFinset.powerset, ∑ A ∈ matroidWeakChains (M ↾ (S : Set α)) j,
        ∑ B ∈ matroidWeakChains (M ／ (S : Set α)) l, f (appendChainAt S A B) := by
  let c : Fin (j + (l + 1)) := Fin.natAdd j 0
  have hc : ∀ A ∈ matroidWeakChains M (j + (l + 1)), A c ∈ M.E.toFinset.powerset :=
    fun A hA => mem_powerset.mpr ((mem_filter.mp hA).2.2 c)
  rw [← Finset.sum_fiberwise_of_maps_to hc]
  apply Finset.sum_congr rfl
  intro S hS
  have hSE := mem_powerset.mp hS
  have hleft {A : Fin j → Finset α} (hA : A ∈ matroidWeakChains (M ↾ (S : Set α)) j) (i : Fin j) :
      A i ⊆ S := by
    simpa only [restrict_ground_toFinset] using (mem_filter.mp hA).2.2 i
  have hright {B : Fin l → Finset α} (hB : B ∈ matroidWeakChains (M ／ (S : Set α)) l) (i : Fin l) :
      B i ⊆ M.E.toFinset \ S := by
    simpa only [contract_ground_toFinset] using (mem_filter.mp hB).2.2 i
  rw [← Finset.sum_product _ _ (fun p : (Fin j → Finset α) × (Fin l → Finset α) =>
    f (appendChainAt S p.1 p.2))]
  symm
  apply Finset.sum_bij (fun p _ => appendChainAt S p.1 p.2)
  · rintro ⟨A, B⟩ h
    obtain ⟨hA, hB⟩ := mem_product.mp h
    have hmA : Monotone A := (mem_filter.mp hA).2.1
    have hmB : Monotone B := (mem_filter.mp hB).2.1
    let tail : Fin (l + 1) → Finset α := Fin.cons S (fun i : Fin l => S ∪ B i)
    have htail : Monotone tail := by
      intro i q
      induction i using Fin.cases with
      | zero =>
        induction q using Fin.cases with
        | zero => intro _; exact le_rfl
        | succ q => intro _; simp [tail]
      | succ i =>
        induction q using Fin.cases with
        | zero => intro hle; simp at hle
        | succ q =>
          intro hle
          simpa [tail] using union_subset_union (Finset.Subset.refl S) (hmB (Fin.succ_le_succ_iff.mp hle))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro i q
      induction i using Fin.addCases <;> induction q using Fin.addCases <;> intro hiq
      · simpa only [appendChainAt, Fin.append_left] using hmA hiq
      · rename_i i q
        have hsq : S ⊆ tail q := by
          simpa only [tail, Fin.cons_zero] using htail (Fin.zero_le q)
        simpa only [appendChainAt, Fin.append_left, Fin.append_right, tail] using (hleft hA i).trans hsq
      · rename_i i q
        have := Fin.isLt q
        change j + i.val ≤ q.val at hiq
        omega
      · rename_i i q
        have hle : i ≤ q := by
          change j + i.val ≤ j + q.val at hiq
          exact Nat.le_of_add_le_add_left hiq
        simpa only [appendChainAt, Fin.append_right, tail] using htail hle
    · intro i
      induction i using Fin.addCases with
      | left i => simpa only [appendChainAt, Fin.append_left] using (hleft hA i).trans hSE
      | right i =>
        rw [appendChainAt, Fin.append_right]
        induction i using Fin.cases with
        | zero => simpa using hSE
        | succ i => simpa using union_subset hSE ((hright hB i).trans sdiff_subset)
    · simp [c, appendChainAt]
  · rintro ⟨A, B⟩ hp ⟨A', B'⟩ hq h
    change appendChainAt S A B = appendChainAt S A' B' at h
    apply Prod.ext
    · funext i
      simpa only [appendChainAt, Fin.append_left] using congrFun h (Fin.castAdd (l + 1) i)
    · funext i
      have hB : B ∈ matroidWeakChains (M ／ (S : Set α)) l := (mem_product.mp hp).2
      have hB' : B' ∈ matroidWeakChains (M ／ (S : Set α)) l := (mem_product.mp hq).2
      have hd {T : Finset α} (hT : T ⊆ M.E.toFinset \ S) : Disjoint S T := by
        exact Finset.disjoint_sdiff.mono_right hT
      have he : S ∪ B i = S ∪ B' i := by
        simpa only [appendChainAt, Fin.append_right, Fin.cons_succ] using congrFun h (Fin.natAdd j i.succ)
      change B i = B' i
      rw [← union_sdiff_cancel_left (hd (hright hB i)), ← union_sdiff_cancel_left (hd (hright hB' i)), he]
  · intro P hP
    obtain ⟨hp, hpc⟩ := mem_filter.mp hP
    change P c = S at hpc
    obtain ⟨hm, hg⟩ := (mem_filter.mp hp).2
    let A (i : Fin j) := P (Fin.castAdd (l + 1) i)
    let B (i : Fin l) := P (Fin.natAdd j i.succ) \ S
    refine ⟨(A, B), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, (fun _ _ hle => hm hle), fun i => ?_⟩
      rw [restrict_ground_toFinset, ← hpc]
      exact hm (show (Fin.castAdd (l + 1) i).val ≤ c.val from i.isLt.le)
    · refine mem_filter.mpr ⟨mem_univ _, ?_, fun i => ?_⟩
      · intro i q hiq
        exact Finset.sdiff_subset_sdiff (hm (show (Fin.natAdd j i.succ).val ≤ (Fin.natAdd j q.succ).val
          from Nat.add_le_add_left (Nat.succ_le_succ hiq) j)) Finset.Subset.rfl
      · rw [contract_ground_toFinset]
        exact Finset.sdiff_subset_sdiff (hg _) Finset.Subset.rfl
    · funext i
      induction i using Fin.addCases with
      | left i => exact Fin.append_left _ _ i
      | right i =>
        rw [appendChainAt, Fin.append_right]
        induction i using Fin.cases with
        | zero => exact hpc.symm
        | succ i =>
          rw [Fin.cons_succ]
          change S ∪ (P (Fin.natAdd j i.succ) \ S) = _
          rw [union_comm]
          exact sdiff_union_of_subset (hpc ▸ hm (show c.val ≤ (Fin.natAdd j i.succ).val from Nat.le_add_right _ _))
  · intros
    rfl

private theorem chainTutteTerm_restrict {α : Type*} [Fintype α] {k : ℕ}
    (M : Matroid α) (i : Fin k) {A S : Finset α} (hA : A ⊆ S) :
    matroidChainTutteSubsetTerm M i A =
      (MvPolynomial.X (i, false) - 1) ^ (M.eRank.toNat - matroidFinsetRank M S) *
        matroidChainTutteSubsetTerm (M ↾ (S : Set α)) i A := by
  have hr : matroidFinsetRank (M ↾ (S : Set α)) A = matroidFinsetRank M A :=
    congrArg ENat.toNat (M.restrict_eRk_eq (Finset.coe_subset.mpr hA))
  have hs : (M ↾ (S : Set α)).eRank.toNat = matroidFinsetRank M S :=
    congrArg ENat.toNat (M.eRank_restrict (X := (S : Set α)))
  have ha := matroidFinsetRank_le_rank (M ↾ (S : Set α)) A
  rw [hr, hs] at ha
  have hS := matroidFinsetRank_le_rank M S
  rw [matroidChainTutteSubsetTerm_eq, matroidChainTutteSubsetTerm_eq, hr, hs,
    show M.eRank.toNat - matroidFinsetRank M A =
      M.eRank.toNat - matroidFinsetRank M S + (matroidFinsetRank M S - matroidFinsetRank M A)
      from by omega, pow_add, mul_assoc]

private theorem rank_contract_sdiff_add {α : Type*} [Fintype α] (M : Matroid α)
    {S U : Finset α} (hSU : S ⊆ U) (hU : U ⊆ M.E.toFinset) :
    matroidFinsetRank (M ／ (S : Set α)) (U \ S) + matroidFinsetRank M S = matroidFinsetRank M U := by
  have h := matroid_eRk_contract_sdiff_add M (Finset.coe_subset.mpr hSU)
    (show (U : Set α) ⊆ M.E by rw [← Set.coe_toFinset M.E]; exact Finset.coe_subset.mpr hU)
  have hn := congrArg ENat.toNat h
  have hr (N : Matroid α) (A : Set α) : N.eRk A ≠ ⊤ :=
    ne_top_of_le_ne_top (N.eRank_ne_top_iff.mpr inferInstance) (N.eRk_le_eRank _)
  rw [ENat.toNat_add (hr _ _) (hr _ _)] at hn
  simpa only [matroidFinsetRank, Finset.coe_sdiff] using hn

private theorem chainTutteTerm_contract {α : Type*} [Fintype α] {k : ℕ}
    (M : Matroid α) (i : Fin k) {S T : Finset α} (hS : S ⊆ M.E.toFinset)
    (hT : T ⊆ M.E.toFinset \ S) :
    matroidChainTutteSubsetTerm M i (S ∪ T) =
      (MvPolynomial.X (i, true) - 1) ^ (S.card - matroidFinsetRank M S) *
        matroidChainTutteSubsetTerm (M ／ (S : Set α)) i T := by
  have h := rank_contract_sdiff_add M (Finset.subset_union_left : S ⊆ S ∪ T)
    (Finset.union_subset hS (hT.trans Finset.sdiff_subset))
  have hd : Disjoint S T := Finset.disjoint_sdiff.mono_right hT
  rw [union_sdiff_cancel_left hd] at h
  have hR := rank_contract_sdiff_add M hS (Finset.Subset.rfl)
  rw [← contract_ground_toFinset M S, matroidFinsetRank_ground, matroidFinsetRank_ground] at hR
  have hc := Finset.card_union_of_disjoint hd
  have ht := matroidFinsetRank_le_card (M ／ (S : Set α)) T
  have hs := matroidFinsetRank_le_card M S
  have hdef : M.eRank.toNat - matroidFinsetRank M (S ∪ T) =
      (M ／ (S : Set α)).eRank.toNat - matroidFinsetRank (M ／ (S : Set α)) T := by omega
  have hnull : (S ∪ T).card - matroidFinsetRank M (S ∪ T) =
      (S.card - matroidFinsetRank M S) + (T.card - matroidFinsetRank (M ／ (S : Set α)) T) := by omega
  rw [matroidChainTutteSubsetTerm_eq, matroidChainTutteSubsetTerm_eq, hdef, hnull, pow_add]
  ac_rfl

private theorem rename_chainTutte_eq_sum {α : Type*} [Fintype α] {j k : ℕ}
    (M : Matroid α) (p : Fin j → Fin k) :
    MvPolynomial.rename (fun x : Fin j × Bool => (p x.1, x.2)) (matroidChainTutte M j) =
      ∑ A ∈ matroidWeakChains M j, ∏ i : Fin j, matroidChainTutteSubsetTerm M (p i) (A i) := by
  simp only [chainTutte_eq_sum_terms, map_sum, map_prod, matroidChainTutteSubsetTerm_eq,
    map_mul, map_pow, map_sub, map_one, MvPolynomial.rename_X]

/-- At the cut after the first `j` positions, sum over the first contraction
set. The earlier chain is in its restriction, and the later chain is in
the matroid obtained by contracting it as well. This gives the recursion
in terms of smaller chain Tutte polynomials. -/
theorem matroidSplitChainTutte_eq_minor_polynomials {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (hn : M.IsNonloop e) (hc : ¬ M.IsColoop e) (j l : ℕ) :
    matroidSplitChainTutte M e (⟨j, by omega⟩ : Fin (j + (l + 1) + 1)) =
      ∑ S ∈ (M ＼ {e}).E.toFinset.powerset,
        (∏ i : Fin j, (MvPolynomial.X (i.castAdd (l + 1), false) - 1) ^
          ((M ＼ {e}).eRank.toNat - matroidFinsetRank (M ＼ {e}) S)) *
        matroidChainTutteSubsetTerm (M ／ {e}) (Fin.natAdd j 0) S *
        (∏ i : Fin l, (MvPolynomial.X (Fin.natAdd j i.succ, true) - 1) ^
          (S.card - matroidFinsetRank (M ／ {e}) S)) *
        MvPolynomial.rename (fun x : Fin j × Bool => (x.1.castAdd (l + 1), x.2))
          (matroidChainTutte ((M ＼ {e}) ↾ (S : Set α)) j) *
        MvPolynomial.rename (fun x : Fin l × Bool => (Fin.natAdd j x.1.succ, x.2))
          (matroidChainTutte ((M ／ {e}) ／ (S : Set α)) l) := by
  rw [matroidSplitChainTutte, matroidRank_deleteElem_of_not_isColoop M e hc,
    matroidFinsetRank_singleton_of_isNonloop M e hn]
  simp only [Nat.sub_self, pow_zero, one_mul]
  set D := M ＼ {e}
  set C := M ／ {e}
  have hE : C.E.toFinset = D.E.toFinset := by
    simp only [C, D, matroidContractElem_groundFinset, matroidDeleteElem_groundFinset]
  rw [sum_weakChains_at D j l]
  apply Finset.sum_congr rfl
  intro S hS
  have hchains : matroidWeakChains (D ／ (S : Set α)) l = matroidWeakChains (C ／ (S : Set α)) l := by
    simp only [matroidWeakChains, contract_ground_toFinset, hE]
  rw [hchains]
  rw [rename_chainTutte_eq_sum (D ↾ (S : Set α)) (Fin.castAdd (l + 1)),
    rename_chainTutte_eq_sum (C ／ (S : Set α)) (fun i : Fin l => Fin.natAdd j i.succ)]
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  have hleft (i : Fin j) : ¬ j ≤ (i.castAdd (l + 1)).val := Nat.not_le_of_lt i.isLt
  have hright (i : Fin (l + 1)) : j ≤ (Fin.natAdd j i).val := Nat.le_add_right _ _
  have hpre (i : Fin j) : A i ⊆ S := by
    simpa only [restrict_ground_toFinset] using (mem_filter.mp hA).2.2 i
  have hpost (i : Fin l) : B i ⊆ C.E.toFinset \ S := by
    simpa only [contract_ground_toFinset] using (mem_filter.mp hB).2.2 i
  have hSC : S ⊆ C.E.toFinset := by rw [hE]; exact mem_powerset.mp hS
  rw [Fin.prod_univ_add, Fin.prod_univ_succ]
  simp only [hleft, hright, ite_true, ite_false, appendChainAt, Fin.append_left,
    Fin.append_right, Fin.cons_zero, Fin.cons_succ]
  simp_rw [fun i => chainTutteTerm_restrict D (Fin.castAdd (l + 1) i) (hpre i),
    fun i => chainTutteTerm_contract C (Fin.natAdd j i.succ) hSC (hpost i),
    Finset.prod_mul_distrib]
  rw [show D.eRank.toNat = M.eRank.toNat from matroidRank_deleteElem_of_not_isColoop M e hc]
  ac_rfl

/-- Enumerate the split polynomial on the actual finite ground. -/
def finiteMatroidSplitChainTutte {α : Type*} (M : Matroid α) [M.Finite]
    (e : M.E) {k : ℕ} (t : Fin (k + 1)) : MvPolynomial (Fin k × Bool) ℤ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidSplitChainTutte (M.restrictSubtype M.E) e t

/-- The split formula applies to finite matroids in any ambient type. -/
theorem finiteMatroidChainTutte_delete_contraction {α : Type*} (M : Matroid α) [M.Finite]
    (e : M.E) (k : ℕ) :
    finiteMatroidChainTutte M k = ∑ t : Fin (k + 1), finiteMatroidSplitChainTutte M e t := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidChainTutte_delete_contraction (M.restrictSubtype M.E) e (by simp) k

private theorem finiteMatroidChainTutte_of_ground_delete {α : Type*}
    (M : Matroid α) [M.Finite] [Fintype M.E] (e : M.E) (k : ℕ) :
    matroidChainTutte (M.restrictSubtype M.E ＼ {e}) k =
      finiteMatroidChainTutte (M ＼ {e.val}) k := by
  rw [← finiteMatroidChainTutte_eq_ambient]
  simpa only [Set.image_singleton] using (matroidGroundRestrictionDeleteIso M {e}).finiteMatroidChainTutte_eq k

private theorem finiteMatroidChainTutte_of_ground_contract {α : Type*}
    (M : Matroid α) [M.Finite] [Fintype M.E] (e : M.E) (k : ℕ) :
    matroidChainTutte (M.restrictSubtype M.E ／ {e}) k =
      finiteMatroidChainTutte (M ／ {e.val}) k := by
  rw [← finiteMatroidChainTutte_eq_ambient]
  simpa only [Set.image_singleton] using (matroidGroundRestrictionContractIso M {e}).finiteMatroidChainTutte_eq k

theorem finiteMatroidChainTutte_delete_add_contract_add_split {α : Type*} (M : Matroid α)
    [M.Finite] (e : M.E) (hn : M.IsNonloop e.val) (hc : ¬ M.IsColoop e.val) (k : ℕ) :
    finiteMatroidChainTutte M (k + 1) =
      finiteMatroidChainTutte (M ＼ {e.val}) (k + 1) +
        finiteMatroidChainTutte (M ／ {e.val}) (k + 1) +
        ∑ t : Fin k, finiteMatroidSplitChainTutte M e t.succ.castSucc := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidChainTutte_delete_add_contract_add_split (M.restrictSubtype M.E) e
    ((matroidGroundRestriction_nonloop_iff M e).mpr hn)
    (fun h => hc ((matroidGroundRestriction_coloop_iff M e).mp h)) k
  rw [finiteMatroidChainTutte_of_ground_delete M e, finiteMatroidChainTutte_of_ground_contract M e] at h
  exact h

theorem finiteMatroidChainTutte_delete_loop {α : Type*} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsLoop e.val) (k : ℕ) :
    finiteMatroidChainTutte M k =
      (∑ t : Fin (k + 1), ∏ i : Fin k,
        if t.val ≤ i.val then MvPolynomial.X (i, true) - 1 else 1) *
          finiteMatroidChainTutte (M ＼ {e.val}) k := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidChainTutte_delete_loop (M.restrictSubtype M.E) e
    ((matroidGroundRestriction_loop_iff M e).mpr he) k
  rwa [finiteMatroidChainTutte_of_ground_delete M e] at h

theorem finiteMatroidChainTutte_contract_coloop {α : Type*} (M : Matroid α) [M.Finite]
    (e : M.E) (he : M.IsColoop e.val) (k : ℕ) :
    finiteMatroidChainTutte M k =
      (∑ t : Fin (k + 1), ∏ i : Fin k,
        if t.val ≤ i.val then 1 else MvPolynomial.X (i, false) - 1) *
          finiteMatroidChainTutte (M ／ {e.val}) k := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidChainTutte_contract_coloop (M.restrictSubtype M.E) e
    ((matroidGroundRestriction_coloop_iff M e).mpr he) k
  rwa [finiteMatroidChainTutte_of_ground_contract M e] at h

end
end DaisyRips
