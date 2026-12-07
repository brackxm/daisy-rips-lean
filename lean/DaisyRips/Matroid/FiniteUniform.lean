/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Tactic

@[expose] public section

open Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A genuine finite uniform matroid, constructed from the independence
axioms. The pinned library has no existing uniform constructor. -/
def finiteUniformMatroid {α : Type*} [Fintype α] (r : ℕ) (E : Set α) : Matroid α :=
  (IndepMatroid.ofFinite (Set.toFinite E) (fun I => I ⊆ E ∧ I.ncard ≤ r)
    (by simp)
    (by
      intro I J hJ hIJ
      exact ⟨hIJ.trans hJ.1, (Set.ncard_le_ncard hIJ).trans hJ.2⟩)
    (by
      intro I J hI hJ hIJ
      have hn : ¬ J ⊆ I := by
        intro hJI
        exact (not_lt_of_ge (Set.ncard_le_ncard hJI)) hIJ
      obtain ⟨e, heJ, heI⟩ := Set.not_subset.mp hn
      refine ⟨e, heJ, heI, Set.insert_subset (hJ.1 heJ) hI.1, ?_⟩
      rw [Set.ncard_insert_of_notMem heI]
      omega)
    (fun {I} hI => hI.1)).matroid

@[simp] theorem finiteUniformMatroid_ground {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) : (finiteUniformMatroid r E).E = E := rfl

@[simp] theorem finiteUniformMatroid_indep_iff {α : Type*} [Fintype α]
    (r : ℕ) (E I : Set α) :
    (finiteUniformMatroid r E).Indep I ↔ I ⊆ E ∧ I.ncard ≤ r := Iff.rfl

theorem finiteUniformMatroid_isBase_of_card {α : Type*} [Fintype α]
    (r : ℕ) (E B : Set α) (hBE : B ⊆ E) (hB : B.ncard = r) :
    (finiteUniformMatroid r E).IsBase B := by
  apply Matroid.Indep.isBase_of_maximal (M := finiteUniformMatroid r E)
    ((finiteUniformMatroid_indep_iff r E B).mpr ⟨hBE, hB.le⟩)
  intro J hJ hBJ
  apply Set.eq_of_subset_of_ncard_le hBJ
  exact ((finiteUniformMatroid_indep_iff r E J).mp hJ).2.trans hB.ge

theorem finiteUniformMatroid_eRank {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) (hr : r ≤ E.ncard) :
    (finiteUniformMatroid r E).eRank = (r : ℕ∞) := by
  obtain ⟨B, hBE, hB⟩ := Set.exists_subset_card_eq hr
  have hb := finiteUniformMatroid_isBase_of_card r E B hBE hB
  rw [← hb.encard_eq_eRank, ← (Set.toFinite B).cast_ncard_eq, hB]

theorem finiteUniformMatroid_isBase_iff {α : Type*} [Fintype α]
    (r : ℕ) (E B : Set α) (hr : r ≤ E.ncard) :
    (finiteUniformMatroid r E).IsBase B ↔ B ⊆ E ∧ B.ncard = r := by
  constructor
  · intro hB
    refine ⟨hB.subset_ground, ?_⟩
    have h := hB.encard_eq_eRank
    rw [finiteUniformMatroid_eRank r E hr, ← (Set.toFinite B).cast_ncard_eq] at h
    exact_mod_cast h
  · rintro ⟨hBE, hB⟩
    exact finiteUniformMatroid_isBase_of_card r E B hBE hB

theorem finiteUniformMatroid_dual {α : Type*} [Fintype α]
    (r : ℕ) (E : Set α) (hr : r ≤ E.ncard) :
    (finiteUniformMatroid r E)✶ = finiteUniformMatroid (E.ncard - r) E := by
  apply Matroid.ext_isBase (by rfl)
  intro B hBE
  change B ⊆ E at hBE
  rw [Matroid.dual_isBase_iff (M := finiteUniformMatroid r E) (show B ⊆ E from hBE),
    finiteUniformMatroid_ground, finiteUniformMatroid_isBase_iff r E (E \ B) hr,
    finiteUniformMatroid_isBase_iff (E.ncard - r) E B (by omega)]
  simp only [Set.sdiff_subset, true_and, hBE]
  rw [Set.ncard_sdiff hBE]
  have hcard := Set.ncard_le_ncard hBE
  omega

theorem matroidSum_dual {α β : Type*} (M : Matroid α) (N : Matroid β) :
    (M.sum N)✶ = M✶.sum N✶ := by
  apply Matroid.ext_isBase (by simp)
  intro B hB
  change B ⊆ (M.sum N).E at hB
  rw [Matroid.dual_isBase_iff (M := M.sum N) hB, Matroid.sum_isBase_iff]
  have hL : Sum.inl ⁻¹' B ⊆ M.E := by
    intro a ha
    have hb := hB ha
    simpa [Matroid.sum_ground] using hb
  have hR : Sum.inr ⁻¹' B ⊆ N.E := by
    intro b hb
    have hh := hB hb
    simpa [Matroid.sum_ground] using hh
  rw [Matroid.sum_isBase_iff, Matroid.dual_isBase_iff hL, Matroid.dual_isBase_iff hR]
  have heL : Sum.inl ⁻¹' ((M.sum N).E \ B) = M.E \ Sum.inl ⁻¹' B := by
    ext x
    simp [Matroid.sum_ground]
  have heR : Sum.inr ⁻¹' ((M.sum N).E \ B) = N.E \ Sum.inr ⁻¹' B := by
    ext x
    simp [Matroid.sum_ground]
  rw [heL, heR]

end

end DaisyRips
