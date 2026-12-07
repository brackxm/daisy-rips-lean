/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CircuitGirth

/-! Rank-independent geometry for finite matroid hyperplanes.

Use this module for flat extension and nonloop mass before the
rank-specific incidence and sphere-count formulas.
-/

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Mass of a flat after deleting the actual dual loops. -/
def matroidNonloopMass {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) : ℕ :=
  (F \ N.loops.toFinset).card

theorem matroidFlat_card_eq_loopMass {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    F.card = N.loops.toFinset.card + matroidNonloopMass N F := by
  exact matroidFlat_card_eq_loops_add_nonloop_part N F hF

theorem matroidNonloopMass_mono {α : Type*} [Fintype α] (N : Matroid α)
    {G F : Finset α} (h : G ⊆ F) :
    matroidNonloopMass N G ≤ matroidNonloopMass N F :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ h)

theorem matroidNonloopMass_le_ground {α : Type*} [Fintype α] (N : Matroid α)
    {F : Finset α} (hF : N.IsFlat (F : Set α)) :
    matroidNonloopMass N F ≤ N.E.toFinset.card - N.loops.toFinset.card := by
  have h := matroidNonloopMass_mono N (matroidFlatFinset_subset_ground N F hF)
  unfold matroidNonloopMass at h
  rw [Finset.card_sdiff_of_subset (matroidLoopsFinset_subset_ground N)] at h
  exact h

theorem matroidFinsetRank_le_nonloopMass {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) : matroidFinsetRank N F ≤ matroidNonloopMass N F := by
  have h := matroidFinsetRank_le_card N (F \ N.loops.toFinset)
  unfold matroidFinsetRank matroidNonloopMass at *
  rw [Finset.coe_sdiff, Set.coe_toFinset,
    N.eRk_eq_eRk_sdiff_eRk_le_zero (F : Set α) (by simp)] at h
  exact h

theorem matroidNonloopMass_sub_eq_card_sdiff {α : Type*} [Fintype α] (N : Matroid α)
    (G F : Finset α) (hG : N.IsFlat (G : Set α)) (hF : N.IsFlat (F : Set α)) (hGF : G ⊆ F) :
    matroidNonloopMass N F - matroidNonloopMass N G = (F \ G).card := by
  rw [Finset.card_sdiff_of_subset hGF, matroidFlat_card_eq_loopMass N F hF,
    matroidFlat_card_eq_loopMass N G hG]
  omega

theorem matroidClosureInsert_rank_succ {α : Type*} [Fintype α] (N : Matroid α)
    (G : Finset α) (hG : N.IsFlat (G : Set α))
    (x : α) (hxE : x ∈ N.E.toFinset) (hxG : x ∉ G) :
    matroidFinsetRank N (matroidClosureFinset N (insert x G)) = matroidFinsetRank N G + 1 := by
  have h := N.eRk_insert_eq_add_one (X := (G : Set α))
    (show x ∈ N.E \ N.closure (G : Set α) by rw [hG.closure]; exact ⟨Set.mem_toFinset.mp hxE, hxG⟩)
  rw [← Finset.coe_insert] at h
  rw [matroidClosureFinset_rank]
  rw [← matroidFinsetRank_natCast N (insert x G), ← matroidFinsetRank_natCast N G,
    ← Nat.cast_succ] at h
  exact_mod_cast h

theorem matroidClosureInsert_contains {α : Type*} [Fintype α] (N : Matroid α)
    (G : Finset α) (hG : N.IsFlat (G : Set α)) (x : α) (hxE : x ∈ N.E.toFinset) :
    insert x G ⊆ matroidClosureFinset N (insert x G) := by
  exact matroidSubset_closureFinset N _ (Finset.insert_subset hxE
    (matroidFlatFinset_subset_ground N G hG))

/-- Every actual flat extends to an actual flat of any prescribed higher
rank, and each added rank increases the mass by at least one. -/
theorem matroidExtendFlat_rank_mass {α : Type*} [Fintype α] (N : Matroid α)
    (G : Finset α) (hG : N.IsFlat (G : Set α)) (j : ℕ)
    (h₁ : matroidFinsetRank N G ≤ j) (h₂ : j ≤ N.eRank.toNat) :
    ∃ F ∈ matroidRankFlatFinsets N j, G ⊆ F ∧
      matroidNonloopMass N G + (j - matroidFinsetRank N G) ≤ matroidNonloopMass N F := by
  induction j with
  | zero =>
    refine ⟨G, (mem_matroidRankFlatFinsets N 0 G).mpr ⟨hG, by omega⟩, subset_rfl, ?_⟩
    simp
  | succ j ih =>
    by_cases h : matroidFinsetRank N G = j+1
    · exact ⟨G,(mem_matroidRankFlatFinsets N _ G).mpr ⟨hG,h⟩,subset_rfl,by rw [h]; simp⟩
    obtain ⟨L,hL,hGL,hML⟩ := ih (by omega) (by omega)
    obtain ⟨hLf,hLr⟩ := (mem_matroidRankFlatFinsets N j L).mp hL
    have hLE := matroidFlatFinset_subset_ground N L hLf
    have hn : (N.E.toFinset \ L).Nonempty := by
      by_contra h0
      have h0' := Finset.not_nonempty_iff_eq_empty.mp h0
      have he : L = N.E.toFinset := Finset.Subset.antisymm hLE (Finset.sdiff_eq_empty_iff_subset.mp h0')
      rw [he] at hLr
      simp only [matroidFinsetRank,Set.coe_toFinset,Matroid.eRk_ground] at hLr
      omega
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hxE,hxL⟩ := Finset.mem_sdiff.mp hx
    let F := matroidClosureFinset N (insert x L)
    have hFf : N.IsFlat (F : Set α) := matroidClosureFinset_isFlat N _
    have hLx : insert x L ⊆ F := matroidClosureInsert_contains N L hLf x hxE
    have hLF : L ⊆ F := Finset.Subset.trans (Finset.subset_insert _ _) hLx
    have hcard : 1 ≤ (F \ L).card := Finset.card_pos.mpr
      ⟨x,Finset.mem_sdiff.mpr ⟨hLx (Finset.mem_insert_self _ _),hxL⟩⟩
    rw [← matroidNonloopMass_sub_eq_card_sdiff N L F hLf hFf hLF] at hcard
    refine ⟨F, (mem_matroidRankFlatFinsets N (j+1) F).mpr ⟨hFf,?_⟩,
      Finset.Subset.trans hGL hLF, ?_⟩
    · rw [show F = matroidClosureFinset N (insert x L) by rfl,
        matroidClosureInsert_rank_succ N L hLf x hxE hxL, hLr]
    omega

/-- For rank `r+1`, the hyperplanes are exactly the rank-`r` flats. -/
theorem matroidHyperplaneFinsets_eq_rankFlats {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (hr : N.eRank.toNat = r+1) :
    matroidHyperplaneFinsets N = matroidRankFlatFinsets N r := by
  ext F
  rw [mem_matroidHyperplaneFinsets, mem_matroidRankFlatFinsets]
  simp [matroidIsHyperplaneFinset, hr]

/-- The maximum nonloop mass of an actual hyperplane. -/
def matroidHyperplaneCap {α : Type*} [Fintype α] (N : Matroid α) : ℕ :=
  (matroidHyperplaneFinsets N).sup (matroidNonloopMass N)

theorem matroidHyperplaneFinsets_sup_card_eq_loopCard_add_cap {α : Type*} [Fintype α]
    (N : Matroid α) (hr : 0 < N.eRank.toNat) :
    (matroidHyperplaneFinsets N).sup Finset.card =
      N.loops.toFinset.card + matroidHyperplaneCap N := by
  unfold matroidHyperplaneCap
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    rw [matroidFlat_card_eq_loopMass N F ((mem_matroidHyperplaneFinsets N F).mp hF).1]
    exact Nat.add_le_add_left (Finset.le_sup (f:=matroidNonloopMass N) hF) _
  · obtain ⟨F, hF, hmax⟩ := Finset.exists_mem_eq_sup _
      ((matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr hr) (matroidNonloopMass N)
    rw [hmax, ← matroidFlat_card_eq_loopMass N F ((mem_matroidHyperplaneFinsets N F).mp hF).1]
    exact Finset.le_sup (f:=Finset.card) hF

theorem matroidGirth_eq_nonloopMass_sub_cap {α : Type*} [Fintype α]
    (M : Matroid α) (hr : 0 < M✶.eRank.toNat) :
    matroidGirth M = ((M.E.toFinset.card - M✶.loops.toFinset.card -
      matroidHyperplaneCap M✶ : ℕ) : ℕ∞) := by
  rw [matroidGirth_eq_ground_card_sub_max_dual_hyperplane M hr,
    matroidHyperplaneFinsets_sup_card_eq_loopCard_add_cap M✶ hr, Nat.sub_add_eq]

/-- The rank gap to a hyperplane reserves at least that much additional mass. -/
theorem matroidFlat_mass_add_rank_gap_le_cap {α : Type*} [Fintype α]
    (N : Matroid α) (r j : ℕ) (hr : N.eRank.toNat = r+1) (hj : j ≤ r)
    (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N j) :
    matroidNonloopMass N F + (r-j) ≤ matroidHyperplaneCap N := by
  obtain ⟨hf, hFr⟩ := (mem_matroidRankFlatFinsets N j F).mp hF
  obtain ⟨G, hG, _, hm⟩ := matroidExtendFlat_rank_mass N F hf r (hFr ▸ hj) (by omega)
  rw [matroidHyperplaneCap, matroidHyperplaneFinsets_eq_rankFlats N r hr, hFr] at *
  exact hm.trans (Finset.le_sup (f:=matroidNonloopMass N) hG)

theorem matroidDualCap_data {α : Type*} [Fintype α]
    (M : Matroid α) (r g : ℕ) (hr : M✶.eRank.toNat = r+1)
    (hG : matroidGirth M = (g:ℕ∞)) :
    r ≤ matroidHyperplaneCap M✶ ∧
      M.E.toFinset.card = M✶.loops.toFinset.card + g + matroidHyperplaneCap M✶ := by
  have hp : 0 < M✶.eRank.toNat := by omega
  have hground := Set.toFinset_congr M.dual_ground
  have hupper : matroidHyperplaneCap M✶ ≤ M.E.toFinset.card - M✶.loops.toFinset.card := by
    apply Finset.sup_le
    intro F hF
    rw [← hground]
    exact matroidNonloopMass_le_ground M✶ ((mem_matroidHyperplaneFinsets M✶ F).mp hF).1
  have hloops : M✶.loops.toFinset.card ≤ M.E.toFinset.card := by
    rw [← hground]
    exact Finset.card_le_card (matroidLoopsFinset_subset_ground M✶)
  obtain ⟨F, hF⟩ := (matroidHyperplaneFinsets_nonempty_iff_rank_pos M✶).mpr hp
  have hcap := Finset.le_sup (f:=matroidNonloopMass M✶) hF
  rw [matroidHyperplaneFinsets_eq_rankFlats M✶ r hr] at hF
  have hmass := matroidFinsetRank_le_nonloopMass M✶ F
  rw [((mem_matroidRankFlatFinsets M✶ r F).mp hF).2] at hmass
  have he := matroidGirth_eq_nonloopMass_sub_cap M hp
  rw [hG] at he
  have hg : g = M.E.toFinset.card - M✶.loops.toFinset.card - matroidHyperplaneCap M✶ := by
    exact_mod_cast he
  exact ⟨hmass.trans hcap, by omega⟩

/-- At the least hyperplane cap, independence is exactly uniform on the
actual nonloops. -/
theorem matroidIndep_iff_nonloop_of_cap_le {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (hr : N.eRank.toNat = r+1)
    (hcap : matroidHyperplaneCap N ≤ r) (I : Set α) :
    N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ r+1 := by
  constructor
  · intro hI
    refine ⟨fun x hx => ⟨hI.subset_ground hx, fun h => (Set.disjoint_left.mp hI.disjoint_loops) hx h⟩, ?_⟩
    have h := hI.encard_le_eRank
    rw [← (Set.toFinite I).cast_ncard_eq, ← matroidRank_natCast N, hr] at h
    exact_mod_cast h
  · rintro ⟨hI,hcard⟩
    by_contra hdep
    let S := I.toFinset
    let F := matroidClosureFinset N S
    have he : matroidFinsetRank N F = matroidFinsetRank N S := matroidClosureFinset_rank N S
    have hS : S.card = I.ncard := (Set.ncard_eq_toFinset_card' I).symm
    have hlt : matroidFinsetRank N S < S.card := by
      apply lt_of_le_of_ne (matroidFinsetRank_le_card N S)
      intro h
      apply hdep
      simpa [S] using (matroidFinsetRank_eq_card_iff N S).mp h
    have hSE : S ⊆ N.E.toFinset := fun x hx => Set.mem_toFinset.mpr (hI (Set.mem_toFinset.mp hx)).1
    have hSF := matroidSubset_closureFinset N S hSE
    have hFS : S ⊆ F \ N.loops.toFinset := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hSF hx, fun h => (hI (Set.mem_toFinset.mp hx)).2 (Set.mem_toFinset.mp h)⟩
    have hm : S.card ≤ matroidNonloopMass N F := Finset.card_le_card hFS
    have hrF : matroidFinsetRank N F ≤ r := by omega
    have hh := matroidFlat_mass_add_rank_gap_le_cap N r _ hr hrF F
      ((mem_matroidRankFlatFinsets N _ F).mpr ⟨matroidClosureFinset_isFlat N S, rfl⟩)
    omega

end
end DaisyRips
