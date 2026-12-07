/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.DualRankCompression
import DaisyRips.Matroid.TutteDeletionContractionRank

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A finite actual hyperplane, expressed by its actual flat and rank gap.
The equivalence with maximal proper actual flats is proved below. -/
def matroidIsHyperplaneFinset {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) : Prop :=
  N.IsFlat (H : Set α) ∧ matroidFinsetRank N H + 1 = N.eRank.toNat

def matroidHyperplaneFinsets {α : Type*} [Fintype α] (N : Matroid α) : Finset (Finset α) :=
  Finset.univ.filter (matroidIsHyperplaneFinset N)

theorem mem_matroidHyperplaneFinsets {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) :
    H ∈ matroidHyperplaneFinsets N ↔ matroidIsHyperplaneFinset N H := by
  simp only [matroidHyperplaneFinsets, Finset.mem_filter, Finset.mem_univ, true_and]

theorem matroidHyperplane_subset_ground {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : matroidIsHyperplaneFinset N H) : H ⊆ N.E.toFinset :=
  matroidFlatFinset_subset_ground N H hH.1

theorem matroidFlat_insert_rank {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : N.IsFlat (H : Set α))
    (e : α) (heE : e ∈ N.E) (heH : e ∉ H) :
    matroidFinsetRank N (insert e H) = matroidFinsetRank N H + 1 := by
  have hecl : e ∉ N.closure (H : Set α) := by rwa [hH.closure]
  have he := N.eRk_insert_eq_add_one ⟨heE, hecl⟩
  have he' : (matroidFinsetRank N (insert e H) : ℕ∞) =
      (matroidFinsetRank N H : ℕ∞) + 1 := by
    rw [matroidFinsetRank_natCast, matroidFinsetRank_natCast]
    simpa only [Finset.coe_insert] using he
  exact_mod_cast he'

theorem matroidFlat_eq_ground_of_rank_eq {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α))
    (hr : matroidFinsetRank N F = N.eRank.toNat) : F = N.E.toFinset := by
  have hg : N.IsFlat (N.E.toFinset : Set α) := by
    rw [Set.coe_toFinset]
    exact Matroid.isFlat_iff_closure_eq.mpr N.closure_ground
  have h := matroidClosureFinset_eq_flat_of_rank_eq N F N.E.toFinset hg
    (matroidFlatFinset_subset_ground N F hF) (hr.trans (matroidFinsetRank_ground N).symm)
  rwa [matroidClosureFinset_eq_self N F hF] at h

/-- Rank-gap hyperplanes are exactly maximal proper actual flats; this
establishes the genuine geometric meaning of the finite representation. -/
theorem matroidHyperplane_iff_maximalProperFlat {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) :
    matroidIsHyperplaneFinset N H ↔
      N.IsFlat (H : Set α) ∧ H ≠ N.E.toFinset ∧
      ∀ F : Finset α, N.IsFlat (F : Set α) → H ⊆ F → F = H ∨ F = N.E.toFinset := by
  constructor
  · rintro ⟨hH, hr⟩
    refine ⟨hH, ?_, ?_⟩
    · intro heq
      rw [heq, matroidFinsetRank_ground] at hr
      omega
    · intro F hF hHF
      by_cases hFH : F = H
      · exact Or.inl hFH
      · right
        have hmono := matroidFinsetRank_mono N H F hHF
        have hbound := matroidFinsetRank_le_rank N F
        have hne : matroidFinsetRank N H ≠ matroidFinsetRank N F := by
          intro heq
          have h := matroidClosureFinset_eq_flat_of_rank_eq N H F hF hHF heq
          rw [matroidClosureFinset_eq_self N H hH] at h
          exact hFH h.symm
        apply matroidFlat_eq_ground_of_rank_eq N F hF
        omega
  · rintro ⟨hH, hproper, hmax⟩
    have hHE := matroidFlatFinset_subset_ground N H hH
    have hdiff : (N.E.toFinset \ H).Nonempty := Finset.sdiff_nonempty.mpr
      (fun h => hproper (Finset.Subset.antisymm hHE h))
    obtain ⟨e, he⟩ := hdiff
    obtain ⟨heE, heH⟩ := Finset.mem_sdiff.mp he
    have hiE : insert e H ⊆ N.E.toFinset := Finset.insert_subset heE hHE
    have hclH : H ⊆ matroidClosureFinset N (insert e H) :=
      Finset.Subset.trans (Finset.subset_insert _ _) (matroidSubset_closureFinset N _ hiE)
    have hm := hmax (matroidClosureFinset N (insert e H))
      (matroidClosureFinset_isFlat N _) hclH
    refine ⟨hH, ?_⟩
    rcases hm with hm | hm
    · have hmemb := matroidSubset_closureFinset N (insert e H) hiE (Finset.mem_insert_self e H)
      rw [hm] at hmemb
      exact False.elim (heH hmemb)
    · have hr := matroidClosureFinset_rank N (insert e H)
      rw [hm, matroidFinsetRank_ground,
        matroidFlat_insert_rank N H hH e (Set.mem_toFinset.mp heE) heH] at hr
      exact hr.symm

theorem matroidCircuit_rank_add_one {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) (hC : M.IsCircuit (C : Set α)) :
    matroidFinsetRank M C + 1 = C.card := by
  have he : (matroidFinsetRank M C : ℕ∞) + 1 = (C.card : ℕ∞) := by
    rw [matroidFinsetRank_natCast]
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hC.eRk_add_one_eq
  exact_mod_cast he

/-- Actual circuits complement exactly to actual hyperplanes in the dual.
The rank and flat conditions are derived from circuit axioms. -/
theorem matroidIsCircuit_iff_dual_complement_hyperplane {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) :
    M.IsCircuit (C : Set α) ↔ C ⊆ M.E.toFinset ∧
      matroidIsHyperplaneFinset M✶ (M.E.toFinset \ C) := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  let H := M.E.toFinset \ C
  have hHE : H ⊆ M✶.E.toFinset := by rw [hg]; exact Finset.sdiff_subset
  constructor
  · intro hC
    have hCE : C ⊆ M.E.toFinset := fun a ha => Set.mem_toFinset.mpr (hC.subset_ground ha)
    have hd := matroidFinsetRank_dual_add_rank M✶ C (by rwa [hg])
    rw [Matroid.dual_dual, hg] at hd
    have hc := matroidCircuit_rank_add_one M C hC
    have hgap : matroidFinsetRank M✶ H + 1 = M✶.eRank.toNat := by
      change matroidFinsetRank M C + M✶.eRank.toNat = matroidFinsetRank M✶ H + C.card at hd
      omega
    have hcl : matroidClosureFinset M✶ H ⊆ H := by
      intro e hecl
      by_contra heH
      have heE : e ∈ M.E.toFinset := by
        apply Set.mem_toFinset.mpr
        simpa only [Matroid.dual_ground] using
          M✶.closure_subset_ground (H : Set α) (Set.mem_toFinset.mp hecl)
      have heC : e ∈ C := by
        by_contra hn
        exact heH (Finset.mem_sdiff.mpr ⟨heE, hn⟩)
      have hI : M.Indep (C.erase e : Set α) := by
        simpa only [Finset.coe_erase] using hC.sdiff_singleton_indep heC
      have hTop := (matroidIndep_iff_dual_complement_rank M (C.erase e)
        (Finset.Subset.trans (Finset.erase_subset _ _) hCE)).mp hI
      have hcomp : M.E.toFinset \ C.erase e = insert e H := by
        rw [← Finset.sdiff_singleton_eq_erase,
          Finset.sdiff_sdiff_eq_sdiff_union (Finset.singleton_subset_iff.mpr heE), Finset.union_singleton]
      rw [hcomp] at hTop
      have hm := matroidFinsetRank_mono M✶ (insert e H) (matroidClosureFinset M✶ H)
        (Finset.insert_subset hecl (matroidSubset_closureFinset M✶ H hHE))
      rw [matroidClosureFinset_rank] at hm
      omega
    have hclosed := Finset.Subset.antisymm hcl (matroidSubset_closureFinset M✶ H hHE)
    have hflat := matroidClosureFinset_isFlat M✶ H
    rw [hclosed] at hflat
    exact ⟨hCE, hflat, hgap⟩
  · rintro ⟨hCE, hHf, hgap⟩
    change matroidFinsetRank M✶ H + 1 = M✶.eRank.toNat at hgap
    have hnot : ¬ M.Indep (C : Set α) := by
      intro hI
      have hr := (matroidIndep_iff_dual_complement_rank M C hCE).mp hI
      change matroidFinsetRank M✶ H = M✶.eRank.toNat at hr
      omega
    apply Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
    refine ⟨⟨hnot, fun a ha => Set.mem_toFinset.mp (hCE ha)⟩, ?_⟩
    intro e heC
    have heE := hCE heC
    have heH : e ∉ H := fun h => (Finset.mem_sdiff.mp h).2 heC
    have hr := matroidFlat_insert_rank M✶ H hHf e
      (by simpa only [Matroid.dual_ground] using Set.mem_toFinset.mp heE) heH
    have hcomp : M.E.toFinset \ C.erase e = insert e H := by
      rw [← Finset.sdiff_singleton_eq_erase,
        Finset.sdiff_sdiff_eq_sdiff_union (Finset.singleton_subset_iff.mpr heE), Finset.union_singleton]
    have hI : M.Indep (C.erase e : Set α) :=
      (matroidIndep_iff_dual_complement_rank M (C.erase e)
        (Finset.Subset.trans (Finset.erase_subset _ _) hCE)).mpr (by
          rw [hcomp, hr]
          exact hgap)
    simpa only [Finset.coe_erase] using hI

/-- The actual circuit and actual dual-hyperplane families are genuinely
equivalent by complementing inside the actual ground. -/
def matroidCircuitHyperplaneEquiv {α : Type*} [Fintype α] (M : Matroid α) :
    ↥(matroidCircuitFinsets M) ≃ ↥(matroidHyperplaneFinsets M✶) where
  toFun C := ⟨M.E.toFinset \ C.1, (mem_matroidHyperplaneFinsets M✶ _).mpr
    ((matroidIsCircuit_iff_dual_complement_hyperplane M C.1).mp
      ((mem_matroidCircuitFinsets M C.1).mp C.2)).2⟩
  invFun H := ⟨M.E.toFinset \ H.1, (mem_matroidCircuitFinsets M _).mpr (by
    apply (matroidIsCircuit_iff_dual_complement_hyperplane M _).mpr
    have hp := (mem_matroidHyperplaneFinsets M✶ H.1).mp H.2
    have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
    have hHE := matroidHyperplane_subset_ground M✶ H.1 hp
    rw [hg] at hHE
    exact ⟨Finset.sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self hHE]⟩)⟩
  left_inv C := by
    apply Subtype.ext
    dsimp
    apply Finset.sdiff_sdiff_eq_self
    intro a ha
    exact Set.mem_toFinset.mpr (((mem_matroidCircuitFinsets M C.1).mp C.2).subset_ground ha)
  right_inv H := by
    apply Subtype.ext
    dsimp
    have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
    have hs := matroidHyperplane_subset_ground M✶ H.1 ((mem_matroidHyperplaneFinsets M✶ H.1).mp H.2)
    rw [hg] at hs
    exact Finset.sdiff_sdiff_eq_self hs

theorem matroidCircuitFinsets_eq_image_dual_hyperplanes {α : Type*} [Fintype α] (M : Matroid α) :
    matroidCircuitFinsets M = (matroidHyperplaneFinsets M✶).image (fun H => M.E.toFinset \ H) := by
  ext C
  constructor
  · intro hC
    let H := (matroidCircuitHyperplaneEquiv M) ⟨C, hC⟩
    refine Finset.mem_image.mpr ⟨H.1, H.2, ?_⟩
    exact congrArg Subtype.val ((matroidCircuitHyperplaneEquiv M).left_inv ⟨C, hC⟩)
  · intro h
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp h
    exact ((matroidCircuitHyperplaneEquiv M).symm ⟨H, hH⟩).2

theorem matroidHyperplaneFinsets_rank_two {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) :
    matroidHyperplaneFinsets N = matroidRankFlatFinsets N 1 := by
  ext H
  rw [mem_matroidHyperplaneFinsets, mem_matroidRankFlatFinsets]
  unfold matroidIsHyperplaneFinset
  norm_num [hr]

theorem matroidHyperplaneFinsets_rank_three {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 3) :
    matroidHyperplaneFinsets N = matroidRankFlatFinsets N 2 := by
  ext H
  rw [mem_matroidHyperplaneFinsets, mem_matroidRankFlatFinsets]
  unfold matroidIsHyperplaneFinset
  norm_num [hr]

end

end DaisyRips
