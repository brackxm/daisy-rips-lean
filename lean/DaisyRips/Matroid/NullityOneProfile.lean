/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ChainTutte
import DaisyRips.Matroid.TutteDeletionContraction
import Mathlib.Combinatorics.Matroid.Sum

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem sum_ground_toFinset {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) :
    (M.sum N).E.toFinset = M.E.toFinset.disjSum N.E.toFinset := by
  ext e
  cases e <;> simp

private theorem preimage_inl_finset {α β : Type*} (B : Finset (α ⊕ β)) :
    Sum.inl ⁻¹' (B : Set (α ⊕ β)) = (B.toLeft : Set α) := by
  ext x
  simp

private theorem preimage_inr_finset {α β : Type*} (B : Finset (α ⊕ β)) :
    Sum.inr ⁻¹' (B : Set (α ⊕ β)) = (B.toRight : Set β) := by
  ext x
  simp

private theorem sum_indep_disjSum {α β : Type*} (M : Matroid α) (N : Matroid β)
    (A : Finset α) (B : Finset β) :
    (M.sum N).Indep (A.disjSum B : Set (α ⊕ β)) ↔ M.Indep (A : Set α) ∧ N.Indep (B : Set β) := by
  simp [Matroid.sum_indep_iff, preimage_inl_finset, preimage_inr_finset]

/-- Every ground subset of a direct sum is uniquely a pair of ground subsets. -/
theorem matroidSum_ground_product {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M : Matroid α) (N : Matroid β) (f : Finset (α ⊕ β) → R) :
    ∑ S ∈ (M.sum N).E.toFinset.powerset, f S =
      ∑ A ∈ M.E.toFinset.powerset, ∑ B ∈ N.E.toFinset.powerset, f (A.disjSum B) := by
  rw [← Finset.sum_product (f := fun p : Finset α × Finset β => f (p.1.disjSum p.2))]
  apply Finset.sum_bij (fun S _ => (S.toLeft, S.toRight))
  · intro S hS
    simpa only [Finset.mem_product, Finset.mem_powerset, sum_ground_toFinset,
      Finset.subset_disjSum] using hS
  · intro S _ T _ h
    simpa only [Finset.toLeft_disjSum_toRight] using
      congrArg (fun p : Finset α × Finset β => p.1.disjSum p.2) h
  · rintro ⟨A, B⟩ h
    refine ⟨A.disjSum B, ?_, by simp⟩
    simpa only [Finset.mem_product, Finset.mem_powerset, sum_ground_toFinset,
      Finset.subset_disjSum, Finset.toLeft_disjSum, Finset.toRight_disjSum] using h
  · intro S _
    rw [Finset.toLeft_disjSum_toRight]

private theorem toFinset_card_eq_rank_of_basis {α : Type*} [Fintype α]
    {M : Matroid α} {A : Finset α} {I : Set α} (h : M.IsBasis I (A : Set α)) :
    I.toFinset.card = matroidFinsetRank M A := by
  simpa [matroidFinsetRank, Set.encard_eq_coe_toFinset_card] using
    congrArg ENat.toNat h.encard_eq_eRk

/-- Rank is additive on subsets of a direct sum. -/
theorem matroidFinsetRank_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {A : Finset α} {B : Finset β}
    (hA : A ⊆ M.E.toFinset) (hB : B ⊆ N.E.toFinset) :
    matroidFinsetRank (M.sum N) (A.disjSum B) = matroidFinsetRank M A + matroidFinsetRank N B := by
  obtain ⟨I, hI⟩ := M.exists_isBasis (A : Set α) (by simpa using hA)
  obtain ⟨J, hJ⟩ := N.exists_isBasis (B : Set β) (by simpa using hB)
  have hIJ : (M.sum N).IsBasis (I.toFinset.disjSum J.toFinset : Set (α ⊕ β))
      (A.disjSum B : Set (α ⊕ β)) := by
    simpa [Matroid.sum_isBasis_iff, preimage_inl_finset, preimage_inr_finset] using And.intro hI hJ
  calc
    _ = (I.toFinset.disjSum J.toFinset).card := by
      simpa only [Finset.toFinset_coe] using
        (toFinset_card_eq_rank_of_basis (A := A.disjSum B) hIJ).symm
    _ = _ := by
      rw [Finset.card_disjSum, toFinset_card_eq_rank_of_basis (A := A) hI,
        toFinset_card_eq_rank_of_basis (A := B) hJ]

/-- The ordinary Tutte polynomial is multiplicative on matroid direct sums. -/
theorem matroidTuttePolynomial_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) :
    matroidTuttePolynomial (M.sum N) = matroidTuttePolynomial M * matroidTuttePolynomial N := by
  have hr := matroidFinsetRank_sum M N
    (A := M.E.toFinset) (B := N.E.toFinset) Finset.Subset.rfl Finset.Subset.rfl
  rw [← sum_ground_toFinset] at hr
  have hrank : (M.sum N).eRank.toNat = M.eRank.toNat + N.eRank.toNat := by
    simpa only [matroidFinsetRank, Set.coe_toFinset, Matroid.eRk_ground] using hr
  unfold matroidTuttePolynomial
  rw [matroidSum_ground_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [Finset.card_disjSum, hrank,
    matroidFinsetRank_sum M N (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)]
  have hdefect : M.eRank.toNat + N.eRank.toNat -
      (matroidFinsetRank M A + matroidFinsetRank N B) =
      (M.eRank.toNat - matroidFinsetRank M A) + (N.eRank.toNat - matroidFinsetRank N B) := by
    have := matroidFinsetRank_le_rank M A
    have := matroidFinsetRank_le_rank N B
    omega
  have hnullity : A.card + B.card - (matroidFinsetRank M A + matroidFinsetRank N B) =
      (A.card - matroidFinsetRank M A) + (B.card - matroidFinsetRank N B) := by
    have := matroidFinsetRank_le_card M A
    have := matroidFinsetRank_le_card N B
    omega
  rw [hdefect, hnullity, pow_add, pow_add]
  ac_rfl

theorem matroidNullityOne_disjSum_iff {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {A : Finset α} {B : Finset β}
    (hA : A ⊆ M.E.toFinset) (hB : B ⊆ N.E.toFinset) :
    A.disjSum B ∈ matroidNullityOneFinsets (M.sum N) ↔
      (A ∈ matroidNullityOneFinsets M ∧ N.Indep (B : Set β)) ∨
      (M.Indep (A : Set α) ∧ B ∈ matroidNullityOneFinsets N) := by
  simp only [mem_matroidNullityOneFinsets, sum_ground_toFinset M N, Finset.subset_disjSum,
    Finset.toLeft_disjSum, Finset.toRight_disjSum, hA, hB, true_and,
    Finset.card_disjSum, matroidFinsetRank_sum M N hA hB,
    ← matroidFinsetNullity_eq_zero_iff]
  have hleA := matroidFinsetRank_le_card M A
  have hleB := matroidFinsetRank_le_card N B
  omega

private theorem nullityOneCircuit_eq_of_minimal {α : Type*} [Fintype α]
    (M : Matroid α) {S T : Finset α} (hS : S ∈ matroidNullityOneFinsets M)
    (hTS : T ⊆ S) (hT : T ∈ matroidNullityOneFinsets M)
    (hmin : ∀ U ⊆ T, U ∈ matroidNullityOneFinsets M → T ⊆ U) :
    matroidNullityOneCircuit M S = T := by
  let C := matroidNullityOneCircuit M S
  obtain ⟨hCS, hC⟩ : C ⊆ S ∧ M.IsCircuit (C : Set α) := matroidNullityOneCircuit_spec M hS
  have hCT := (matroidNullityOne_subset_iff M hS hTS hCS hC).mp hT
  have hn := (matroidNullityOne_subset_iff M hS hCS hCS hC).mpr Finset.Subset.rfl
  exact Finset.Subset.antisymm hCT (hmin C hCT hn)

private theorem nullityOneCircuit_sum_left {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {A : Finset α} {B : Finset β}
    (hA : A ∈ matroidNullityOneFinsets M) (hB : N.Indep (B : Set β)) :
    matroidNullityOneCircuit (M.sum N) (A.disjSum B) =
      (matroidNullityOneCircuit M A).disjSum (∅ : Finset β) := by
  let C := matroidNullityOneCircuit M A
  obtain ⟨hCA, hC⟩ : C ⊆ A ∧ M.IsCircuit (C : Set α) := matroidNullityOneCircuit_spec M hA
  have hAE := ((mem_matroidNullityOneFinsets M A).mp hA).1
  have hBE : B ⊆ N.E.toFinset := by simpa using hB.subset_ground
  have hCE := hCA.trans hAE
  have hCS := (matroidNullityOne_subset_iff M hA hCA hCA hC).mpr Finset.Subset.rfl
  apply nullityOneCircuit_eq_of_minimal (M.sum N)
    ((matroidNullityOne_disjSum_iff M N hAE hBE).mpr (.inl ⟨hA, hB⟩))
    (Finset.disjSum_mono hCA (Finset.empty_subset B))
    ((matroidNullityOne_disjSum_iff M N hCE (Finset.empty_subset _)).mpr (.inl ⟨hCS, by simp⟩))
  intro U hU hUn
  have hUL := (Finset.subset_disjSum.mp hU).1
  have hUR : U.toRight = ∅ := Finset.subset_empty.mp (Finset.subset_disjSum.mp hU).2
  have hUp := (U.toLeft_disjSum_toRight).symm.trans (congrArg (U.toLeft.disjSum ·) hUR)
  rw [hUp] at hUn
  have hL : U.toLeft ∈ matroidNullityOneFinsets M := by
    rcases (matroidNullityOne_disjSum_iff M N (hUL.trans hCE) (Finset.empty_subset _)).mp hUn with
      h | h
    · exact h.1
    · simpa [mem_matroidNullityOneFinsets] using h.2
  have hCL := (matroidNullityOne_subset_iff M hA (hUL.trans hCA) hCA hC).mp hL
  exact Finset.disjSum_subset.mpr ⟨hCL, Finset.empty_subset _⟩

private theorem nullityOneCircuit_sum_right {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {A : Finset α} {B : Finset β}
    (hA : M.Indep (A : Set α)) (hB : B ∈ matroidNullityOneFinsets N) :
    matroidNullityOneCircuit (M.sum N) (A.disjSum B) =
      (∅ : Finset α).disjSum (matroidNullityOneCircuit N B) := by
  let C := matroidNullityOneCircuit N B
  obtain ⟨hCB, hC⟩ : C ⊆ B ∧ N.IsCircuit (C : Set β) := matroidNullityOneCircuit_spec N hB
  have hAE : A ⊆ M.E.toFinset := by simpa using hA.subset_ground
  have hBE := ((mem_matroidNullityOneFinsets N B).mp hB).1
  have hCE := hCB.trans hBE
  have hCS := (matroidNullityOne_subset_iff N hB hCB hCB hC).mpr Finset.Subset.rfl
  apply nullityOneCircuit_eq_of_minimal (M.sum N)
    ((matroidNullityOne_disjSum_iff M N hAE hBE).mpr (.inr ⟨hA, hB⟩))
    (Finset.disjSum_mono (Finset.empty_subset A) hCB)
    ((matroidNullityOne_disjSum_iff M N (Finset.empty_subset _) hCE).mpr (.inr ⟨by simp, hCS⟩))
  intro U hU hUn
  have hUR := (Finset.subset_disjSum.mp hU).2
  have hUL : U.toLeft = ∅ := Finset.subset_empty.mp (Finset.subset_disjSum.mp hU).1
  have hUp := (U.toLeft_disjSum_toRight).symm.trans (congrArg (·.disjSum U.toRight) hUL)
  rw [hUp] at hUn
  have hR : U.toRight ∈ matroidNullityOneFinsets N := by
    rcases (matroidNullityOne_disjSum_iff M N (Finset.empty_subset _) (hUR.trans hCE)).mp hUn with
      h | h
    · simpa [mem_matroidNullityOneFinsets] using h.1
    · exact h.2
  have hCR := (matroidNullityOne_subset_iff N hB (hUR.trans hCB) hCB hC).mp hR
  exact Finset.disjSum_subset.mpr ⟨Finset.empty_subset _, hCR⟩

private theorem sum_weightedIndependent_ground {α R : Type*} [Fintype α] [Semiring R]
    (M : Matroid α) (t : R) :
    (∑ A ∈ M.E.toFinset.powerset, if M.Indep (A : Set α) then t ^ A.card else 0) =
      ∑ A ∈ (matroidIndependenceFamily M).toFinset, t ^ A.card := by
  rw [← Finset.sum_filter]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_toFinset, mem_matroidIndependenceFamily]
  exact ⟨And.right, fun h => ⟨by simpa using h.subset_ground, h⟩⟩

/-- Independent-set enumerators multiply under direct sum at every evaluation. -/
theorem matroidWeightedIndependentSum_sum {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (M : Matroid α) (N : Matroid β) (t : R) :
    (∑ A ∈ (matroidIndependenceFamily (M.sum N)).toFinset, t ^ A.card) =
      (∑ A ∈ (matroidIndependenceFamily M).toFinset, t ^ A.card) *
        (∑ B ∈ (matroidIndependenceFamily N).toFinset, t ^ B.card) := by
  rw [← sum_weightedIndependent_ground, ← sum_weightedIndependent_ground,
    ← sum_weightedIndependent_ground, matroidSum_ground_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  simp only [sum_indep_disjSum, Finset.card_disjSum, pow_add]
  split_ifs <;> simp_all

/-- The independent-set enumerator of a direct sum is the product of those of
its summands. -/
theorem matroidFaceEnumerator_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) :
    faceEnumerator (matroidIndependenceFamily (M.sum N)) =
      faceEnumerator (matroidIndependenceFamily M) * faceEnumerator (matroidIndependenceFamily N) :=
  matroidWeightedIndependentSum_sum M N (Polynomial.X : Polynomial ℚ)

theorem matroidIndependentSetCount_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) :
    matroidIndependentSetCount (M.sum N) =
      matroidIndependentSetCount M * matroidIndependentSetCount N := by
  simpa [matroidIndependentSetCount] using matroidWeightedIndependentSum_sum M N (1 : ℕ)

/-- A sum over actual ground subsets splits into sets avoiding e and sets
obtained by inserting e into a subset of the deletion ground. -/
theorem matroidSum_ground_delete_insert {α β : Type*} [Fintype α] [AddCommMonoid β]
    (M : Matroid α) {e : α} (he : e ∈ M.E) (f : Finset α → β) :
    ∑ S ∈ M.E.toFinset.powerset, f S =
      (∑ S ∈ (M ＼ {e}).E.toFinset.powerset, f S) +
        ∑ S ∈ (M ＼ {e}).E.toFinset.powerset, f (insert e S) := by
  have hE : insert e (M.E.toFinset \ {e}) = M.E.toFinset := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase (Set.mem_toFinset.mpr he)]
  conv_lhs => rw [← hE, Finset.sum_powerset_insert (by simp)]
  rw [matroidDeleteElem_groundFinset]

theorem matroidNullityOne_mem_deleteElem_iff {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) {B : Finset α} (hB : B ⊆ (M ＼ {e}).E.toFinset) :
    B ∈ matroidNullityOneFinsets (M ＼ {e}) ↔ B ∈ matroidNullityOneFinsets M := by
  rw [matroidDeleteElem_groundFinset] at hB
  simp only [mem_matroidNullityOneFinsets, matroidFinsetRank_deleteElem M e B hB,
    matroidDeleteElem_groundFinset, hB, hB.trans Finset.sdiff_subset, true_and]

theorem matroidNullityOneCircuit_deleteElem {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) {B : Finset α} (hB : B ∈ matroidNullityOneFinsets (M ＼ {e})) :
    matroidNullityOneCircuit (M ＼ {e}) B = matroidNullityOneCircuit M B := by
  have hBM := (matroidNullityOne_mem_deleteElem_iff M e
    ((mem_matroidNullityOneFinsets _ _).mp hB).1).mp hB
  obtain ⟨hCB, hC⟩ := matroidNullityOneCircuit_spec _ hB
  exact (matroidNullityOneCircuit_eq M hBM hCB hC.of_delete).symm

theorem matroidNullityOne_mem_insert_nonloop_iff {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) {B : Finset α}
    (hB : B ⊆ (M ＼ {e}).E.toFinset) :
    insert e B ∈ matroidNullityOneFinsets M ↔ B ∈ matroidNullityOneFinsets (M ／ {e}) := by
  rw [matroidDeleteElem_groundFinset] at hB
  have heB : e ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 (by simp)
  have hr := matroidFinsetRank_contractElem_add_singleton M e he.mem_ground B hB
  rw [matroidFinsetRank_singleton_of_isNonloop M e he] at hr
  have hE : insert e B ⊆ M.E.toFinset :=
    Finset.insert_subset_iff.mpr ⟨Set.mem_toFinset.mpr he.mem_ground, hB.trans Finset.sdiff_subset⟩
  simp only [mem_matroidNullityOneFinsets, hE, matroidContractElem_groundFinset, hB,
    true_and, Finset.card_insert_of_notMem heB]
  omega

/-- A set of nullity one in both minors has the same restricted matroid
in the deletion and in the contraction. -/
theorem matroidNullityOneOverlap_restrict_delete_eq_contract {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) {B : Finset α}
    (hD : B ∈ matroidNullityOneFinsets (M ＼ {e}))
    (hC : B ∈ matroidNullityOneFinsets (M ／ {e})) :
    (M ＼ {e}) ↾ (B : Set α) = (M ／ {e}) ↾ (B : Set α) := by
  obtain ⟨hB, hD⟩ := (mem_matroidNullityOneFinsets _ _).mp hD
  have hC := ((mem_matroidNullityOneFinsets _ _).mp hC).2
  rw [matroidDeleteElem_groundFinset] at hB
  have hr := matroidFinsetRank_contractElem_add_singleton M e he.mem_ground B hB
  rw [matroidFinsetRank_singleton_of_isNonloop M e he] at hr
  rw [matroidFinsetRank_deleteElem M e B hB] at hD
  have hecl : e ∉ M.closure (B : Set α) := by
    intro hecl
    have h : matroidFinsetRank M (insert e B) = matroidFinsetRank M B := by
      unfold matroidFinsetRank
      rw [Finset.coe_insert, ← M.eRk_closure_eq (insert e (B : Set α)),
        Matroid.closure_insert_eq_of_mem_closure hecl, M.eRk_closure_eq]
    omega
  have heB : e ∉ (B : Set α) := fun h =>
    (Finset.mem_sdiff.mp (hB h)).2 (Finset.mem_singleton_self e)
  rw [Matroid.restrict_eq_restrict_iff]
  intro I hI
  have heI : e ∉ I := fun h => heB (hI h)
  rw [Matroid.delete_indep_iff, Set.disjoint_singleton_right, he.contractElem_indep_iff,
    and_iff_left heI, and_iff_right heI]
  exact ⟨fun h => (h.insert_indep_iff_of_notMem heI).mpr
    ⟨he.mem_ground, fun hc => hecl (M.closure_subset_closure hI hc)⟩,
    fun h => h.subset (Set.subset_insert _ _)⟩

/-- The unique circuit of the contracted nullity-one set is obtained by
erasing the contracted element from the unique circuit before contraction. -/
theorem matroidNullityOneCircuit_contractElem {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) {B : Finset α}
    (hB : B ∈ matroidNullityOneFinsets (M ／ {e})) :
    matroidNullityOneCircuit (M ／ {e}) B = (matroidNullityOneCircuit M (insert e B)).erase e := by
  have hBE := (mem_matroidNullityOneFinsets _ _).mp hB |>.1
  have hBD : B ⊆ (M ＼ {e}).E.toFinset := by
    rwa [matroidContractElem_groundFinset, ← matroidDeleteElem_groundFinset] at hBE
  have hBI := (matroidNullityOne_mem_insert_nonloop_iff M he hBD).mpr hB
  let C := matroidNullityOneCircuit (M ／ {e}) B
  obtain ⟨hCB, hC⟩ : C ⊆ B ∧ (M ／ {e}).IsCircuit (C : Set α) :=
    matroidNullityOneCircuit_spec _ hB
  obtain ⟨D, hD, hCD, hDC⟩ := hC.exists_subset_isCircuit_of_contract
  have hDsub : D ⊆ (insert e B : Finset α) := by
    rw [Finset.coe_insert, ← Set.union_singleton]
    exact hDC.trans (Set.union_subset_union (Finset.coe_subset.mpr hCB) Set.Subset.rfl)
  have hEq := matroidNullityOneCircuit_eq M (C := D.toFinset) hBI
    (Finset.coe_subset.mp (by simpa using hDsub)) (by simpa using hD)
  have heC : e ∉ C := fun h => by
    have := hC.subset_ground h
    simp [Matroid.contract_ground] at this
  change C = _
  rw [hEq]
  apply Finset.coe_injective
  rw [Finset.coe_erase, Set.coe_toFinset]
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hCD hx, by rintro rfl; exact heC hx⟩
  · intro x hx
    rcases hDC hx.1 with h | h
    · exact h
    · exact (hx.2 h).elim

/-- Overlap means that the unique circuit of the inserted set avoids e. -/
theorem matroidNullityOneCircuit_insert_avoids_iff {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) {B : Finset α} (hB : B ⊆ (M ＼ {e}).E.toFinset)
    (hBI : insert e B ∈ matroidNullityOneFinsets M) :
    e ∉ matroidNullityOneCircuit M (insert e B) ↔ B ∈ matroidNullityOneFinsets (M ＼ {e}) := by
  let C := matroidNullityOneCircuit M (insert e B)
  obtain ⟨hCB, hC⟩ : C ⊆ insert e B ∧ M.IsCircuit (C : Set α) :=
    matroidNullityOneCircuit_spec M hBI
  have heB : e ∉ B := fun h => by
    rw [matroidDeleteElem_groundFinset] at hB
    exact (Finset.mem_sdiff.mp (hB h)).2 (by simp)
  rw [matroidNullityOne_mem_deleteElem_iff M e hB,
    matroidNullityOne_subset_iff M hBI (Finset.subset_insert _ _) hCB hC]
  exact ⟨fun h x hx => (Finset.mem_insert.mp (hCB hx)).resolve_left (fun hxe => h (by simpa only [hxe] using hx)),
    fun h hc => heB (h hc)⟩

/-- A nullity-one set contributes u^|B| times (1+v) to the power given by
the number of elements outside its unique circuit. -/
def matroidNullityOneProfileTerm {α : Type*} [Fintype α]
    (M : Matroid α) (B : Finset α) : MvPolynomial Bool ℕ :=
  if B ∈ matroidNullityOneFinsets M then
    MvPolynomial.X false ^ B.card *
      (1 + MvPolynomial.X true) ^ (B.card - (matroidNullityOneCircuit M B).card)
  else 0

/-- The bivariate nullity-one profile `Xi`. The variables `false` and `true` are
u and v respectively. The grouped weight counts all smaller nullity-one sets
according to how many elements have been removed. -/
def matroidNullityOneProfile {α : Type*} [Fintype α] (M : Matroid α) : MvPolynomial Bool ℕ :=
  ∑ B ∈ M.E.toFinset.powerset, matroidNullityOneProfileTerm M B

private def profileIndependentTerm {α : Type*} (M : Matroid α) (A : Finset α) :
    MvPolynomial Bool ℕ :=
  if M.Indep (A : Set α) then (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ A.card else 0

private theorem nullityOne_not_indep {α : Type*} [Fintype α]
    {M : Matroid α} {A : Finset α} (hA : A ∈ matroidNullityOneFinsets M) :
    ¬ M.Indep (A : Set α) := by
  intro hi
  have h1 := ((mem_matroidNullityOneFinsets M A).mp hA).2
  have h0 := (matroidFinsetNullity_eq_zero_iff M A).mpr hi
  omega

private theorem profileTerm_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {A : Finset α} {B : Finset β}
    (hA : A ⊆ M.E.toFinset) (hB : B ⊆ N.E.toFinset) :
    matroidNullityOneProfileTerm (M.sum N) (A.disjSum B) =
      matroidNullityOneProfileTerm M A * profileIndependentTerm N B +
        profileIndependentTerm M A * matroidNullityOneProfileTerm N B := by
  have hsum := matroidNullityOne_disjSum_iff M N hA hB
  by_cases hl : A ∈ matroidNullityOneFinsets M ∧ N.Indep (B : Set β)
  · have hnot := nullityOne_not_indep hl.1
    have hc := nullityOneCircuit_sum_left M N hl.1 hl.2
    have hbound := Finset.card_le_card (matroidNullityOneCircuit_spec M hl.1).1
    have he : A.card + B.card - (matroidNullityOneCircuit M A).card =
        (A.card - (matroidNullityOneCircuit M A).card) + B.card := by omega
    simp only [matroidNullityOneProfileTerm, profileIndependentTerm,
      ite_eq_left (hsum.mpr (.inl hl)), ite_eq_left hl.1, ite_eq_left hl.2,
      ite_eq_right hnot, zero_mul, add_zero, hc, Finset.card_disjSum, Finset.card_empty,
      add_zero, he, pow_add, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  · by_cases hr : M.Indep (A : Set α) ∧ B ∈ matroidNullityOneFinsets N
    · have hnot := nullityOne_not_indep hr.2
      have hc := nullityOneCircuit_sum_right M N hr.1 hr.2
      have hbound := Finset.card_le_card (matroidNullityOneCircuit_spec N hr.2).1
      have he : A.card + B.card - (matroidNullityOneCircuit N B).card =
          A.card + (B.card - (matroidNullityOneCircuit N B).card) := by omega
      simp only [matroidNullityOneProfileTerm, profileIndependentTerm,
        ite_eq_left (hsum.mpr (.inr hr)), ite_eq_left hr.1, ite_eq_left hr.2,
        ite_eq_right hnot, mul_zero, zero_add, hc, Finset.card_disjSum, Finset.card_empty,
        zero_add, he, pow_add, mul_pow]
      exact mul_mul_mul_comm _ _ _ _
    · rw [matroidNullityOneProfileTerm, ite_eq_right fun h => (hsum.mp h).elim hl hr]
      unfold matroidNullityOneProfileTerm profileIndependentTerm
      split_ifs <;> simp_all

/-- In a direct sum, precisely one summand supplies a nullity-one subset.
The independent-set terms on the right are evaluated at u(1+v). -/
theorem matroidNullityOneProfile_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) :
    matroidNullityOneProfile (M.sum N) =
      matroidNullityOneProfile M *
        (∑ B ∈ (matroidIndependenceFamily N).toFinset,
          (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ B.card) +
      (∑ A ∈ (matroidIndependenceFamily M).toFinset,
          (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ A.card) *
        matroidNullityOneProfile N := by
  unfold matroidNullityOneProfile
  rw [matroidSum_ground_product]
  calc
    _ = ∑ A ∈ M.E.toFinset.powerset, ∑ B ∈ N.E.toFinset.powerset,
          (matroidNullityOneProfileTerm M A * profileIndependentTerm N B +
            profileIndependentTerm M A * matroidNullityOneProfileTerm N B) := by
      apply Finset.sum_congr rfl
      intro A hA
      exact Finset.sum_congr rfl fun B hB =>
        profileTerm_sum M N (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      simp only [profileIndependentTerm, sum_weightedIndependent_ground]

/-- The profile Omega of the subsets of nullity one in both minors. -/
def matroidNullityOneOverlap {α : Type*} [Fintype α] (M : Matroid α) (e : α) :
    MvPolynomial Bool ℕ :=
  ∑ B ∈ (M ＼ {e}).E.toFinset.powerset,
    if B ∈ matroidNullityOneFinsets (M ＼ {e}) then
      matroidNullityOneProfileTerm (M ／ {e}) B else 0

private theorem profileTerm_delete {α : Type*} [Fintype α] (M : Matroid α) (e : α)
    {B : Finset α} (hB : B ⊆ (M ＼ {e}).E.toFinset) :
    matroidNullityOneProfileTerm M B = matroidNullityOneProfileTerm (M ＼ {e}) B := by
  have hiff := matroidNullityOne_mem_deleteElem_iff M e hB
  by_cases h : B ∈ matroidNullityOneFinsets (M ＼ {e})
  · simp only [matroidNullityOneProfileTerm, ite_eq_left (hiff.mp h), ite_eq_left h,
      matroidNullityOneCircuit_deleteElem M e h]
  · simp only [matroidNullityOneProfileTerm, ite_eq_right (mt hiff.mpr h), ite_eq_right h]

private theorem profileTerm_insert_nonloop {α : Type*} [Fintype α] (M : Matroid α)
    {e : α} (he : M.IsNonloop e) {B : Finset α} (hB : B ⊆ (M ＼ {e}).E.toFinset) :
    matroidNullityOneProfileTerm M (insert e B) =
      MvPolynomial.X false * matroidNullityOneProfileTerm (M ／ {e}) B +
        MvPolynomial.X false * MvPolynomial.X true *
          (if B ∈ matroidNullityOneFinsets (M ＼ {e}) then
            matroidNullityOneProfileTerm (M ／ {e}) B else 0) := by
  have heB : e ∉ B := fun h => by
    rw [matroidDeleteElem_groundFinset] at hB
    exact (Finset.mem_sdiff.mp (hB h)).2 (by simp)
  by_cases hn : B ∈ matroidNullityOneFinsets (M ／ {e})
  · have hi := (matroidNullityOne_mem_insert_nonloop_iff M he hB).mpr hn
    have hC := matroidNullityOneCircuit_contractElem M he hn
    let C := matroidNullityOneCircuit M (insert e B)
    have hCB := Finset.card_le_card (matroidNullityOneCircuit_spec M hi).1
    rw [Finset.card_insert_of_notMem heB] at hCB
    change C.card ≤ B.card + 1 at hCB
    change matroidNullityOneCircuit (M ／ {e}) B = C.erase e at hC
    by_cases hD : B ∈ matroidNullityOneFinsets (M ＼ {e})
    · have hnot := (matroidNullityOneCircuit_insert_avoids_iff M e hB hi).mpr hD
      have hCB' := Finset.card_le_card (show C ⊆ B from by
        intro x hx
        have hx' := (matroidNullityOneCircuit_spec M hi).1 hx
        exact (Finset.mem_insert.mp hx').resolve_left (fun hxe => hnot (by simpa only [hxe] using hx)))
      rw [Finset.erase_eq_of_notMem hnot] at hC
      simp only [matroidNullityOneProfileTerm, ite_eq_left hi, ite_eq_left hn, ite_eq_left hD,
        Finset.card_insert_of_notMem heB, hC]
      rw [show B.card + 1 - C.card = B.card - C.card + 1 by omega, pow_succ, pow_succ]
      ring
    · have hmem : e ∈ C := by
        by_contra h
        exact hD ((matroidNullityOneCircuit_insert_avoids_iff M e hB hi).mp h)
      have hcard := Finset.card_erase_of_mem hmem
      simp only [matroidNullityOneProfileTerm, ite_eq_left hi, ite_eq_left hn, ite_eq_right hD, mul_zero,
        add_zero, Finset.card_insert_of_notMem heB, hC, hcard]
      rw [show B.card + 1 - C.card = B.card - (C.card - 1) by
        have : 0 < C.card := Finset.card_pos.mpr ⟨e, hmem⟩
        omega, pow_succ]
      ac_rfl
  · have hni := mt (matroidNullityOne_mem_insert_nonloop_iff M he hB).mp hn
    simp [matroidNullityOneProfileTerm, hni, hn]

theorem matroidNullityOneProfile_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    matroidNullityOneProfile M = matroidNullityOneProfile (M ＼ {e}) +
      MvPolynomial.X false * matroidNullityOneProfile (M ／ {e}) +
        MvPolynomial.X false * MvPolynomial.X true * matroidNullityOneOverlap M e := by
  unfold matroidNullityOneProfile matroidNullityOneOverlap
  rw [matroidSum_ground_delete_insert M he.mem_ground,
    matroidContractElem_groundFinset, ← matroidDeleteElem_groundFinset, Finset.mul_sum,
    Finset.mul_sum]
  conv_rhs => rw [add_assoc, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun B hB => profileTerm_delete M e (Finset.mem_powerset.mp hB))
    (Finset.sum_congr rfl fun B hB => profileTerm_insert_nonloop M he (Finset.mem_powerset.mp hB))

theorem matroidNullityOneProfile_coloop {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsColoop e) :
    matroidNullityOneProfile M =
      (1 + MvPolynomial.X false * (1 + MvPolynomial.X true)) *
        matroidNullityOneProfile (M ／ {e}) := by
  rw [matroidNullityOneProfile_delete_contraction M he.isNonloop]
  have h := M.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he)
  rw [← h, matroidNullityOneOverlap, ← h]
  have hoverlap : (∑ B ∈ (M ／ {e}).E.toFinset.powerset,
      if B ∈ matroidNullityOneFinsets (M ／ {e}) then
        matroidNullityOneProfileTerm (M ／ {e}) B else 0) = matroidNullityOneProfile (M ／ {e}) := by
    unfold matroidNullityOneProfile
    apply Finset.sum_congr rfl
    intro B _
    by_cases hn : B ∈ matroidNullityOneFinsets (M ／ {e}) <;>
      simp [hn, matroidNullityOneProfileTerm]
  rw [hoverlap]
  ring


theorem matroidNullityOne_mem_insert_loop_iff {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsLoop e) {B : Finset α}
    (hB : B ⊆ (M ＼ {e}).E.toFinset) :
    insert e B ∈ matroidNullityOneFinsets M ↔ (M ＼ {e}).Indep (B : Set α) := by
  have hD := M.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr he)
  rw [matroidDeleteElem_groundFinset] at hB
  have heB : e ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 (by simp)
  have hr := matroidFinsetRank_contractElem_add_singleton M e he.mem_ground B hB
  rw [matroidFinsetRank_singleton_of_isLoop M e he, add_zero, hD] at hr
  have hE : insert e B ⊆ M.E.toFinset :=
    Finset.insert_subset_iff.mpr ⟨Set.mem_toFinset.mpr he.mem_ground, hB.trans Finset.sdiff_subset⟩
  have hle := matroidFinsetRank_le_card (M ＼ {e}) B
  simp only [mem_matroidNullityOneFinsets, hE, true_and, Finset.card_insert_of_notMem heB,
    ← hr, ← matroidFinsetRank_eq_card_iff]
  omega

theorem matroidNullityOneProfile_loop {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsLoop e) :
    matroidNullityOneProfile M = matroidNullityOneProfile (M ＼ {e}) +
      MvPolynomial.X false * ∑ B ∈ (matroidIndependenceFamily (M ＼ {e})).toFinset,
        (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ B.card := by
  have hind :
      ((M ＼ {e}).E.toFinset.powerset.filter fun B : Finset α => (M ＼ {e}).Indep (B : Set α)) =
        (matroidIndependenceFamily (M ＼ {e})).toFinset := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_toFinset,
      mem_matroidIndependenceFamily]
    exact ⟨And.right, fun h => ⟨fun x hx => Set.mem_toFinset.mpr (h.subset_ground hx), h⟩⟩
  unfold matroidNullityOneProfile
  rw [matroidSum_ground_delete_insert M he.mem_ground, ← hind, Finset.mul_sum, Finset.sum_filter]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun B hB => profileTerm_delete M e (Finset.mem_powerset.mp hB)
  · apply Finset.sum_congr rfl
    intro B hB
    have hBE := Finset.mem_powerset.mp hB
    have heB : e ∉ B := fun h => by
      rw [matroidDeleteElem_groundFinset] at hBE
      exact (Finset.mem_sdiff.mp (hBE h)).2 (by simp)
    by_cases hI : (M ＼ {e}).Indep (B : Set α)
    · have hBI := (matroidNullityOne_mem_insert_loop_iff M he hBE).mpr hI
      have hC := matroidNullityOneCircuit_eq M hBI
        (show ({e} : Finset α) ⊆ insert e B by simp) (by simpa using he.isCircuit)
      simp only [matroidNullityOneProfileTerm, ite_eq_left hBI, ite_eq_left hI, hC,
        Finset.card_insert_of_notMem heB, Finset.card_singleton, Nat.add_sub_cancel,
        mul_pow, pow_succ]
      ac_rfl
    · have hBI := mt (matroidNullityOne_mem_insert_loop_iff M he hBE).mp hI
      simp only [matroidNullityOneProfileTerm, ite_eq_right hBI, ite_eq_right hI]

/-- The grouped profile is also the generating polynomial of nested
nullity-one pairs, with exponents |B| and |B|-|A|. -/
theorem matroidNullityOneProfile_eq_sum_pairs {α : Type*} [Fintype α] (M : Matroid α) :
    matroidNullityOneProfile M =
      ∑ B ∈ matroidNullityOneFinsets M, MvPolynomial.X false ^ B.card *
        ∑ A ∈ B.powerset.filter (fun A => A ∈ matroidNullityOneFinsets M),
          MvPolynomial.X true ^ (B.card - A.card) := by
  rw [matroidNullityOneProfile]
  simp only [matroidNullityOneProfileTerm, ← Finset.sum_filter]
  have heq : M.E.toFinset.powerset.filter (· ∈ matroidNullityOneFinsets M) =
      matroidNullityOneFinsets M := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidNullityOneFinsets]
    tauto
  rw [heq]
  apply Finset.sum_congr rfl
  intro B hB
  congr 1
  let C := matroidNullityOneCircuit M B
  obtain ⟨hCB, hC⟩ : C ⊆ B ∧ M.IsCircuit (C : Set α) := matroidNullityOneCircuit_spec M hB
  have hsum : (∑ A ∈ B.powerset.filter (fun A => A ∈ matroidNullityOneFinsets M),
      (MvPolynomial.X true : MvPolynomial Bool ℕ) ^ (B.card - A.card)) =
      ∑ D ∈ (B \ C).powerset, MvPolynomial.X true ^ D.card := by
    apply Finset.sum_bij (fun A _ => B \ A)
    · intro A hA
      obtain ⟨hAB', hn⟩ := Finset.mem_filter.mp hA
      have hAB := Finset.mem_powerset.mp hAB'
      have hCA := (matroidNullityOne_subset_iff M hB hAB hCB hC).mp hn
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl hCA)
    · intro A hA D hD heq
      have hAB := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hDB := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
      simpa [Finset.sdiff_sdiff_eq_self hAB, Finset.sdiff_sdiff_eq_self hDB] using
        congrArg (B \ ·) heq
    · intro D hD
      have hDC := Finset.mem_powerset.mp hD
      have hDB := hDC.trans Finset.sdiff_subset
      have hsub : C ⊆ B \ D := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hCB hx, fun hd => (Finset.mem_sdiff.mp (hDC hd)).2 hx⟩
      exact ⟨B \ D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
        (matroidNullityOne_subset_iff M hB Finset.sdiff_subset hCB hC).mpr hsub⟩,
        Finset.sdiff_sdiff_eq_self hDB⟩
    · intro A hA
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)]
  rw [hsum, ← Finset.card_sdiff_of_subset hCB]
  generalize B \ C = T
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ, Finset.sum_powerset_insert hx, mul_add, mul_one,
      ih, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_powerset.mp hS h)), pow_succ]


/-- Select the chain coefficients with both nullities one and assign their
powers of u and v. This is the second-chain specialization as a linear
coefficient operation with natural exponents. -/
def matroidNullityOneChainSpecialization (r : ℕ) :
    MvPolynomial (Bool × Bool) ℤ →+ MvPolynomial Bool ℤ :=
  let L : (((Bool × Bool) →₀ ℕ) →₀ ℤ) →ₗ[ℤ] MvPolynomial Bool ℤ :=
    Finsupp.lsum ℤ fun d => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight
      (if d (false, true) = 1 ∧ d (true, true) = 1 then
        MvPolynomial.X false ^ (r + 1 - d (true, false)) *
          MvPolynomial.X true ^ (d (false, false) - d (true, false)) else 0)
  L.toAddMonoidHom.comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem matroidNullityOneProfile_eq_chainSpecialization {α : Type*} [Fintype α]
    (M : Matroid α) :
    MvPolynomial.map (Nat.castRingHom ℤ) (matroidNullityOneProfile M) =
      matroidNullityOneChainSpecialization M.eRank.toNat (matroidSecondChainWhitney M) := by
  rw [matroidNullityOneProfile_eq_sum_pairs, matroidSecondChainWhitney]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.map_X]
  have hterm (B : Finset α) (hB : B ∈ M.E.toFinset.powerset) :
      (∑ A ∈ B.powerset, matroidNullityOneChainSpecialization M.eRank.toNat
        (MvPolynomial.monomial (matroidChainExponents M A B) 1)) =
      if B ∈ matroidNullityOneFinsets M then
        MvPolynomial.X false ^ B.card *
          ∑ A ∈ B.powerset.filter (fun A => A ∈ matroidNullityOneFinsets M),
            MvPolynomial.X true ^ (B.card - A.card) else 0 := by
    have hexp (A : Finset α) (hA : A ∈ B.powerset) :
        matroidNullityOneChainSpecialization M.eRank.toNat
          (MvPolynomial.monomial (matroidChainExponents M A B) 1) =
        if A ∈ matroidNullityOneFinsets M ∧ B ∈ matroidNullityOneFinsets M then
          MvPolynomial.X false ^ B.card * MvPolynomial.X true ^ (B.card - A.card) else 0 := by
      have hBE := Finset.mem_powerset.mp hB
      have hAB := Finset.mem_powerset.mp hA
      have hAE := hAB.trans hBE
      unfold matroidNullityOneChainSpecialization
      change Finsupp.lsum ℤ (fun d => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight
        (if d (false, true) = 1 ∧ d (true, true) = 1 then
          MvPolynomial.X false ^ (M.eRank.toNat + 1 - d (true, false)) *
            MvPolynomial.X true ^ (d (false, false) - d (true, false)) else 0))
        (Finsupp.single (matroidChainExponents M A B) (1 : ℤ)) = _
      rw [Finsupp.lsum_single]
      simp only [LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, one_smul,
        matroidChainExponents, Finsupp.add_apply]
      simp only [Finsupp.single_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
        and_false, and_true, ite_false, ite_true, add_zero, zero_add,
        mem_matroidNullityOneFinsets, hBE, hAE, true_and]
      split_ifs with h
      · have a := matroidFinsetRank_le_rank M A
        have b := matroidFinsetRank_le_rank M B
        have c := matroidFinsetRank_le_card M A
        have d := matroidFinsetRank_le_card M B
        have hp : M.eRank.toNat + 1 - (M.eRank.toNat - matroidFinsetRank M B) = B.card := by omega
        have hq : (M.eRank.toNat - matroidFinsetRank M A) -
            (M.eRank.toNat - matroidFinsetRank M B) = B.card - A.card := by omega
        rw [hp, hq]
      · rfl
    rw [Finset.sum_congr rfl hexp]
    by_cases h : B ∈ matroidNullityOneFinsets M
    · simp only [h, and_true, ite_true, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    · simp [h]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext B
  simp [mem_matroidNullityOneFinsets]

end

end DaisyRips
