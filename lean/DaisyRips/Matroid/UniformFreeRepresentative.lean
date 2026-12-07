/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FiniteUniform
import DaisyRips.Matroid.RankTwoSingletonIso

open Set Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A fixed finite enumeration order for the representative sum type.
Combinatorial and isomorphism statements do not require this order. -/
abbrev finiteSumEnumerationOrder (α β : Type*) [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  LinearOrder.lift' (Fintype.equivFin (α ⊕ β)) (Fintype.equivFin (α ⊕ β)).injective

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

def matroidRankTwoLoopRepresentative (k ell : ℕ) : Matroid (Fin k ⊕ Fin ell) :=
  (finiteUniformMatroid 2 (Set.univ : Set (Fin k))).sum (Matroid.loopyOn Set.univ)

def matroidUniformFreeRepresentative (n g : ℕ) : Matroid (Fin (g + 1) ⊕ Fin (n - g - 1)) :=
  (finiteUniformMatroid (g - 1) (Set.univ : Set (Fin (g + 1)))).sum (Matroid.freeOn Set.univ)

theorem matroidSum_loopy_eRank {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (L : Set β) : (M.sum (Matroid.loopyOn L)).eRank = M.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hb : (M.sum (Matroid.loopyOn L)).IsBase (Sum.inl '' B) := by
    rw [Matroid.sum_isBase_iff]
    have hpreL : Sum.inl ⁻¹' (Sum.inl '' B : Set (α ⊕ β)) = B :=
      Set.preimage_image_eq B Sum.inl_injective
    have hpreR : Sum.inr ⁻¹' (Sum.inl '' B : Set (α ⊕ β)) = ∅ := by ext x; simp
    rw [hpreL, hpreR]
    exact ⟨hB, by simp⟩
  rw [← hb.encard_eq_eRank, ← hB.encard_eq_eRank,
    ← (Set.toFinite (Sum.inl '' B : Set (α ⊕ β))).cast_ncard_eq,
    ← (Set.toFinite B).cast_ncard_eq, Set.ncard_image_of_injective B Sum.inl_injective]

@[simp] theorem matroidRankTwoLoopRepresentative_ground (k ell : ℕ) :
    (matroidRankTwoLoopRepresentative k ell).E = Set.univ := by
  ext x
  cases x <;> simp [matroidRankTwoLoopRepresentative, Matroid.sum_ground]

theorem matroidRankTwoLoopRepresentative_eRank (k ell : ℕ) (hk : 2 ≤ k) :
    (matroidRankTwoLoopRepresentative k ell).eRank = 2 := by
  rw [matroidRankTwoLoopRepresentative, matroidSum_loopy_eRank,
    finiteUniformMatroid_eRank 2 Set.univ (by simpa using hk)]
  norm_num

theorem matroidRankTwoLoopRepresentative_nonloop_iff (k ell : ℕ) (x : Fin k ⊕ Fin ell) :
    (matroidRankTwoLoopRepresentative k ell).IsNonloop x ↔ x ∈ Sum.inl '' Set.univ := by
  rw [← Matroid.indep_singleton]
  cases x <;> simp [matroidRankTwoLoopRepresentative, Matroid.sum_indep_iff,
    finiteUniformMatroid_indep_iff, Matroid.loopyOn_indep_iff, Set.preimage]

theorem matroidRankTwoLoopRepresentative_loops (k ell : ℕ) :
    (matroidRankTwoLoopRepresentative k ell).loops = Sum.inr '' Set.univ := by
  ext x
  have hE : x ∈ (matroidRankTwoLoopRepresentative k ell).E := by simp
  have h := not_congr ((Matroid.not_isLoop_iff hE).trans
    (matroidRankTwoLoopRepresentative_nonloop_iff k ell x))
  cases x <;> simpa [Matroid.isLoop_iff] using h

theorem matroidRankTwoLoopRepresentative_nonloops (k ell : ℕ) :
    (matroidRankTwoLoopRepresentative k ell).E \ (matroidRankTwoLoopRepresentative k ell).loops =
      Sum.inl '' Set.univ := by
  rw [matroidRankTwoLoopRepresentative_ground, matroidRankTwoLoopRepresentative_loops]
  ext x
  cases x <;> simp

theorem matroidRankTwoLoopRepresentative_loop_ncard (k ell : ℕ) :
    (matroidRankTwoLoopRepresentative k ell).loops.ncard = ell := by
  rw [matroidRankTwoLoopRepresentative_loops, Set.ncard_image_of_injective _ Sum.inr_injective]
  simp

theorem matroidRankTwoLoopRepresentative_nonloop_ncard (k ell : ℕ) :
    ((matroidRankTwoLoopRepresentative k ell).E \ (matroidRankTwoLoopRepresentative k ell).loops).ncard = k := by
  rw [matroidRankTwoLoopRepresentative_nonloops, Set.ncard_image_of_injective _ Sum.inl_injective]
  simp

theorem matroidRankTwoLoopRepresentative_nonloopPairs (k ell : ℕ) :
    matroidNonloopPairsIndependent (matroidRankTwoLoopRepresentative k ell) := by
  intro e f he hf hef
  obtain ⟨i, _, rfl⟩ := (matroidRankTwoLoopRepresentative_nonloop_iff k ell e).mp he
  obtain ⟨j, _, rfl⟩ := (matroidRankTwoLoopRepresentative_nonloop_iff k ell f).mp hf
  have hij : i ≠ j := fun h => hef (congrArg Sum.inl h)
  have hpreL : Sum.inl ⁻¹' ({Sum.inl i, Sum.inl j} : Set (Fin k ⊕ Fin ell)) = {i, j} := by
    ext x; simp
  have hpreR : Sum.inr ⁻¹' ({Sum.inl i, Sum.inl j} : Set (Fin k ⊕ Fin ell)) = ∅ := by
    ext x; simp
  rw [matroidRankTwoLoopRepresentative, Matroid.sum_indep_iff, hpreL, hpreR]
  simp [finiteUniformMatroid_indep_iff, Set.ncard_pair hij]

theorem matroidRankTwoLoopRepresentative_cap_one (k ell : ℕ) (hk : 2 ≤ k) :
    matroidMaxParallelClassSize (matroidRankTwoLoopRepresentative k ell) = 1 :=
  matroidNonloopPairs_capOne _ (matroidRankTwoLoopRepresentative_eRank k ell hk)
    (matroidRankTwoLoopRepresentative_nonloopPairs k ell)

theorem matroidUniformFreeRepresentative_dual (n g : ℕ) (hg : 1 ≤ g) :
    (matroidUniformFreeRepresentative n g)✶ = matroidRankTwoLoopRepresentative (g + 1) (n - g - 1) := by
  rw [matroidUniformFreeRepresentative, matroidSum_dual,
    finiteUniformMatroid_dual (g - 1) Set.univ (by simp; omega), Matroid.freeOn_dual_eq]
  have hc : (Set.univ : Set (Fin (g + 1))).ncard - (g - 1) = 2 := by simp; omega
  rw [hc]
  rfl

@[simp] theorem matroidUniformFreeRepresentative_ground (n g : ℕ) :
    (matroidUniformFreeRepresentative n g).E = Set.univ := by
  ext x
  cases x <;> simp [matroidUniformFreeRepresentative, Matroid.sum_ground]

theorem matroidUniformFreeRepresentative_ground_card (n g : ℕ) (hn : g + 1 ≤ n) :
    (matroidUniformFreeRepresentative n g).E.toFinset.card = n := by
  rw [matroidUniformFreeRepresentative_ground]
  simp only [Set.toFinset_univ, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

theorem matroidUniformFreeRepresentative_dual_rank (n g : ℕ) (hg : 1 ≤ g) :
    (matroidUniformFreeRepresentative n g)✶.eRank = 2 := by
  rw [matroidUniformFreeRepresentative_dual n g hg]
  exact matroidRankTwoLoopRepresentative_eRank _ _ (by omega)

theorem matroidUniformFreeRepresentative_rank (n g : ℕ) (hg : 1 ≤ g) (hn : g + 1 ≤ n) :
    (matroidUniformFreeRepresentative n g).eRank = (n - 2 : ℕ) := by
  have h := matroidRank_add_dual_rank (matroidUniformFreeRepresentative n g)
  rw [matroidUniformFreeRepresentative_dual_rank n g hg,
    matroidUniformFreeRepresentative_ground_card n g hn] at h
  have hnat : (matroidUniformFreeRepresentative n g).eRank.toNat = n - 2 := by
    simp only [ENat.toNat_ofNat] at h
    exact Nat.eq_sub_of_add_eq h
  rw [← matroidRank_natCast (matroidUniformFreeRepresentative n g), hnat]

theorem matroidUniformFreeRepresentative_girth (n g : ℕ) (hg : 1 ≤ g) (hn : g + 1 ≤ n) :
    matroidGirth (matroidUniformFreeRepresentative n g) = (g : ℕ∞) := by
  have h := matroidGirth_dual_rank_two (matroidUniformFreeRepresentative n g)
    (matroidUniformFreeRepresentative_dual_rank n g hg)
  change matroidGirth (matroidUniformFreeRepresentative n g) =
    (((matroidUniformFreeRepresentative n g).E.toFinset.card -
      (matroidUniformFreeRepresentative n g)✶.loops.toFinset.card -
      matroidMaxParallelClassSize (matroidUniformFreeRepresentative n g)✶ : ℕ) : ℕ∞) at h
  rw [matroidUniformFreeRepresentative_ground_card n g hn,
    matroidUniformFreeRepresentative_dual n g hg,
    matroidRankTwoLoopRepresentative_cap_one _ _ (by omega)] at h
  have hloops : (matroidRankTwoLoopRepresentative (g + 1) (n - g - 1)).loops.toFinset.card = n - g - 1 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact matroidRankTwoLoopRepresentative_loop_ncard _ _
  rw [hloops, show n - (n - g - 1) - 1 = g by omega] at h
  exact h

theorem matroidUniformFreeRepresentative_profile (n g : ℕ) (hg : 1 ≤ g) (hn : g + 1 ≤ n) :
    matroidCorankTwoReferenceProfile (matroidUniformFreeRepresentative n g) g := by
  apply (matroidCorankTwo_cap_one_iff_reference_profile _
    (matroidUniformFreeRepresentative_dual_rank n g hg) g
    (matroidUniformFreeRepresentative_girth n g hg hn)).mp
  rw [matroidUniformFreeRepresentative_dual n g hg]
  exact matroidRankTwoLoopRepresentative_cap_one _ _ (by omega)

theorem matroidUniformFreeRepresentative_sphere_value (n g : ℕ) (hg : 4 ≤ g) (hn : g + 1 ≤ n) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidUniformFreeRepresentative n g)) : ℚ) =
      matroidCorankTwoGlobalReference n g := by
  have h := (matroidSphereCount_corank_two_global_minimum (matroidUniformFreeRepresentative n g)
    (matroidUniformFreeRepresentative_dual_rank n g (by omega)) g hg
    (matroidUniformFreeRepresentative_girth n g (by omega) hn)).2.mpr
      (matroidUniformFreeRepresentative_profile n g (by omega) hn)
  rw [matroidUniformFreeRepresentative_ground_card n g hn] at h
  exact h.symm

theorem matroidUniformFreeRepresentative_integralH3_finrank_value (n g : ℕ)
    (hg : 4 ≤ g) (hn : g + 1 ≤ n) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily (matroidUniformFreeRepresentative n g))))) : ℚ) =
      matroidCorankTwoGlobalReference n g := by
  have h := (matroidScaleTwoRipsIntegralH3_finrank_corank_two_global_minimum
    (matroidUniformFreeRepresentative n g) (matroidUniformFreeRepresentative_dual_rank n g (by omega))
    g hg (matroidUniformFreeRepresentative_girth n g (by omega) hn)).2.mpr
      (matroidUniformFreeRepresentative_profile n g (by omega) hn)
  rw [matroidUniformFreeRepresentative_ground_card n g hn] at h
  exact h.symm

end

end DaisyRips
