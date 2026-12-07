/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.TutteDuality

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

theorem matroidDeleteElem_groundFinset {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) :
    (M ＼ {e}).E.toFinset = M.E.toFinset \ {e} := by
  calc
    (M ＼ {e}).E.toFinset = (M.E \ ({e} : Set α)).toFinset :=
      Set.toFinset_congr (M.delete_ground _)
    _ = M.E.toFinset \ ({e} : Set α).toFinset := Set.toFinset_sdiff _ _
    _ = M.E.toFinset \ {e} := by rw [Set.toFinset_singleton]

theorem matroidContractElem_groundFinset {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) :
    (M ／ {e}).E.toFinset = M.E.toFinset \ {e} := by
  calc
    (M ／ {e}).E.toFinset = (M.E \ ({e} : Set α)).toFinset :=
      Set.toFinset_congr (M.contract_ground _)
    _ = M.E.toFinset \ ({e} : Set α).toFinset := Set.toFinset_sdiff _ _
    _ = M.E.toFinset \ {e} := by rw [Set.toFinset_singleton]

theorem matroidFinsetRank_ground {α : Type*} [Fintype α] (M : Matroid α) :
    matroidFinsetRank M M.E.toFinset = M.eRank.toNat := by
  simp only [matroidFinsetRank, Set.coe_toFinset, Matroid.eRk_ground]

theorem matroidFinsetRank_deleteElem {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (S : Finset α) (hS : S ⊆ M.E.toFinset \ {e}) :
    matroidFinsetRank (M ＼ {e}) S = matroidFinsetRank M S := by
  have hg : (S : Set α) ⊆ M.E \ {e} := by
    intro a ha
    have hs := Finset.mem_sdiff.mp (hS ha)
    exact ⟨Set.mem_toFinset.mp hs.1, fun he => hs.2 (by simpa using he)⟩
  exact congrArg ENat.toNat (M.restrict_eRk_eq hg)

theorem matroidRank_deleteElem {α : Type*} [Fintype α] (M : Matroid α) (e : α) :
    (M ＼ {e}).eRank.toNat = matroidFinsetRank M (M.E.toFinset \ {e}) := by
  rw [← matroidFinsetRank_ground (M ＼ {e}), matroidDeleteElem_groundFinset]
  exact matroidFinsetRank_deleteElem M e _ (Finset.Subset.refl _)

/-- Contraction rank loss is the actual rank of the contracted singleton. -/
theorem matroidRank_contractElem_add_singleton {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E) :
    (M ／ {e}).eRank.toNat + matroidFinsetRank M {e} = M.eRank.toNat := by
  have heg : e ∈ M.E.toFinset := Set.mem_toFinset.mpr he
  have hc := matroidRank_add_dual_rank (M✶ ＼ {e})
  have hd := matroidFinsetRank_dual_add_rank M (M.E.toFinset \ {e}) Finset.sdiff_subset
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  rw [matroidDeleteElem_groundFinset, hg] at hc
  rw [Finset.sdiff_sdiff_eq_self (by simpa using heg)] at hd
  have hn : (M✶ ＼ {e}).eRank.toNat = matroidFinsetRank M✶ (M.E.toFinset \ {e}) := by
    rw [matroidRank_deleteElem, hg]
  rw [← hn] at hd
  change (M✶ ＼ {e}).eRank.toNat + (M ／ {e}).eRank.toNat = _ at hc
  omega

/-- Actual contraction subset rank comes from library dual ranks, without
assuming a contraction-rank formula or a circuit-count comparison. -/
theorem matroidFinsetRank_contractElem_add_singleton {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E)
    (S : Finset α) (hS : S ⊆ M.E.toFinset \ {e}) :
    matroidFinsetRank (M ／ {e}) S + matroidFinsetRank M {e} =
      matroidFinsetRank M (insert e S) := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hgn : (M✶ ＼ {e}).E.toFinset = M.E.toFinset \ {e} := by
    rw [matroidDeleteElem_groundFinset, hg]
  have hd := matroidFinsetRank_dual_add_rank (M✶ ＼ {e}) S (by rwa [hgn])
  rw [hgn] at hd
  have hdel := matroidFinsetRank_deleteElem M✶ e ((M.E.toFinset \ {e}) \ S)
    (by rw [hg]; exact Finset.sdiff_subset)
  rw [hdel] at hd
  have hdual := matroidFinsetRank_dual_add_rank M ((M.E.toFinset \ {e}) \ S)
    (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
  have hsE : S ⊆ M.E.toFinset := Finset.Subset.trans hS Finset.sdiff_subset
  rw [Finset.sdiff_sdiff_eq_sdiff_union hsE,
    Finset.sdiff_sdiff_eq_self (by simpa using Set.mem_toFinset.mpr he),
    Finset.singleton_union] at hdual
  have ht := matroidRank_contractElem_add_singleton M e he
  have hc := matroidRank_add_dual_rank (M✶ ＼ {e})
  rw [hgn] at hc
  have hcard := Finset.card_sdiff_add_card_eq_card hS
  change matroidFinsetRank (M ／ {e}) S + (M✶ ＼ {e}).eRank.toNat = _ at hd
  change (M✶ ＼ {e}).eRank.toNat + (M ／ {e}).eRank.toNat = _ at hc
  omega

end

end DaisyRips
