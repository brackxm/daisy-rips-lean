/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.DualRankPolynomial

open Finset Set Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

def matroidClosureFinset {α : Type*} [Fintype α] (N : Matroid α) (S : Finset α) : Finset α :=
  (N.closure (S : Set α)).toFinset

theorem matroidClosureFinset_isFlat {α : Type*} [Fintype α] (N : Matroid α) (S : Finset α) :
    N.IsFlat (matroidClosureFinset N S : Set α) := by
  simpa only [matroidClosureFinset, Set.coe_toFinset] using N.isFlat_closure (S : Set α)

theorem matroidClosureFinset_rank {α : Type*} [Fintype α] (N : Matroid α) (S : Finset α) :
    matroidFinsetRank N (matroidClosureFinset N S) = matroidFinsetRank N S := by
  simp only [matroidFinsetRank, matroidClosureFinset, Set.coe_toFinset, Matroid.eRk_closure_eq]

theorem matroidSubset_closureFinset {α : Type*} [Fintype α]
    (N : Matroid α) (S : Finset α) (hS : S ⊆ N.E.toFinset) : S ⊆ matroidClosureFinset N S := by
  intro a ha
  apply Set.mem_toFinset.mpr
  exact N.subset_closure (S : Set α) (fun x hx => Set.mem_toFinset.mp (hS hx)) ha

theorem matroidFlatFinset_subset_ground {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) : F ⊆ N.E.toFinset := by
  intro a ha
  exact Set.mem_toFinset.mpr (hF.subset_ground ha)

theorem matroidClosureFinset_subset_flat {α : Type*} [Fintype α]
    (N : Matroid α) (S F : Finset α) (hF : N.IsFlat (F : Set α)) (hS : S ⊆ F) :
    matroidClosureFinset N S ⊆ F := by
  intro a ha
  have h := N.closure_mono (show (S : Set α) ⊆ F from hS) (Set.mem_toFinset.mp ha)
  rwa [hF.closure] at h

theorem matroidFinsetRank_mono {α : Type*} [Fintype α]
    (N : Matroid α) (S F : Finset α) (hS : S ⊆ F) :
    matroidFinsetRank N S ≤ matroidFinsetRank N F :=
  ENat.toNat_le_toNat (N.eRk_mono hS) (N.isRkFinite_of_finite F.finite_toSet).eRk_lt_top.ne

/-- Equal-rank containment in an actual flat determines actual closure. -/
theorem matroidClosureFinset_eq_flat_of_rank_eq {α : Type*} [Fintype α]
    (N : Matroid α) (S F : Finset α) (hF : N.IsFlat (F : Set α))
    (hS : S ⊆ F) (hr : matroidFinsetRank N S = matroidFinsetRank N F) :
    matroidClosureFinset N S = F := by
  apply Finset.coe_injective
  rw [matroidClosureFinset, Set.coe_toFinset]
  have he : N.eRk (F : Set α) ≤ N.eRk (S : Set α) := by
    rw [← matroidFinsetRank_natCast N S, ← matroidFinsetRank_natCast N F, hr]
  have hf := N.isRkFinite_of_finite S.finite_toSet
  exact (hf.closure_eq_closure_of_subset_of_eRk_ge_eRk hS he).trans hF.closure

def matroidRankFlatFinsets {α : Type*} [Fintype α] (N : Matroid α) (j : ℕ) :
    Finset (Finset α) :=
  Finset.univ.filter (fun F : Finset α => N.IsFlat (F : Set α) ∧ matroidFinsetRank N F = j)

theorem mem_matroidRankFlatFinsets {α : Type*} [Fintype α]
    (N : Matroid α) (j : ℕ) (F : Finset α) :
    F ∈ matroidRankFlatFinsets N j ↔ N.IsFlat (F : Set α) ∧ matroidFinsetRank N F = j := by
  simp only [matroidRankFlatFinsets, Finset.mem_filter, Finset.mem_univ, true_and]

def matroidClosureFiberFinsets {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) :
    Finset (Finset α) :=
  N.E.toFinset.powerset.filter (fun S => matroidClosureFinset N S = F)

theorem mem_matroidClosureFiberFinsets {α : Type*} [Fintype α]
    (N : Matroid α) (F S : Finset α) :
    S ∈ matroidClosureFiberFinsets N F ↔ S ⊆ N.E.toFinset ∧ matroidClosureFinset N S = F := by
  simp only [matroidClosureFiberFinsets, Finset.mem_filter, Finset.mem_powerset]

theorem matroidClosureFiber_subset {α : Type*} [Fintype α]
    (N : Matroid α) (F S : Finset α) (hS : S ∈ matroidClosureFiberFinsets N F) : S ⊆ F := by
  obtain ⟨hSE, hcl⟩ := (mem_matroidClosureFiberFinsets N F S).mp hS
  rw [← hcl]
  exact matroidSubset_closureFinset N S hSE

theorem matroidClosureFiber_rank {α : Type*} [Fintype α]
    (N : Matroid α) (F S : Finset α) (hS : S ∈ matroidClosureFiberFinsets N F) :
    matroidFinsetRank N S = matroidFinsetRank N F := by
  rw [← ((mem_matroidClosureFiberFinsets N F S).mp hS).2, matroidClosureFinset_rank]

def matroidClosureFiberPolynomial {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) :
    Polynomial ℚ :=
  ∑ S ∈ matroidClosureFiberFinsets N F,
    (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - S.card)

def matroidFlatWeight {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) : Polynomial ℚ :=
  (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - F.card) *
    (1 + Polynomial.X) ^ F.card

theorem matroidWeightedPowerset_eq_flatWeight {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ⊆ N.E.toFinset) :
    (∑ S ∈ F.powerset, (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - S.card)) =
      matroidFlatWeight N F := by
  have hcard := Finset.card_le_card hF
  unfold matroidFlatWeight
  calc
    _ = ∑ S ∈ F.powerset,
        (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - F.card) *
          Polynomial.X ^ (F.card - S.card) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSC := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [← pow_add]
      congr 1
      omega
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [one_pow, one_mul] using
        Finset.sum_pow_mul_eq_add_pow (1 : Polynomial ℚ) Polynomial.X F

/-- A weighted rank stratum inside an actual flat is partitioned by its
unique actual closure, without a supplied incidence classification. -/
theorem matroidFlat_rankStratum_eq_sum_closureFibers {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) (j : ℕ) :
    (∑ S ∈ F.powerset.filter (fun S => matroidFinsetRank N S = j),
      (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - S.card)) =
      ∑ G ∈ (matroidRankFlatFinsets N j).filter (fun G => G ⊆ F),
        matroidClosureFiberPolynomial N G := by
  have hFE := matroidFlatFinset_subset_ground N F hF
  have hmap : ∀ S ∈ F.powerset.filter (fun S => matroidFinsetRank N S = j),
      matroidClosureFinset N S ∈ (matroidRankFlatFinsets N j).filter (fun G => G ⊆ F) := by
    intro S hS
    obtain ⟨hSF, hr⟩ := Finset.mem_filter.mp hS
    have hs := Finset.mem_powerset.mp hSF
    apply Finset.mem_filter.mpr
    refine ⟨(mem_matroidRankFlatFinsets N j _).mpr ⟨matroidClosureFinset_isFlat N S, ?_⟩,
      matroidClosureFinset_subset_flat N S F hF hs⟩
    rwa [matroidClosureFinset_rank]
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro G hG
  obtain ⟨hGr, hGF⟩ := Finset.mem_filter.mp hG
  obtain ⟨hGflat, hGrank⟩ := (mem_matroidRankFlatFinsets N j G).mp hGr
  unfold matroidClosureFiberPolynomial
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidClosureFiberFinsets]
  constructor
  · rintro ⟨⟨hSF, hr⟩, hcl⟩
    exact ⟨Finset.Subset.trans hSF hFE, hcl⟩
  · rintro ⟨hSE, hcl⟩
    have hf : S ∈ matroidClosureFiberFinsets N G :=
      (mem_matroidClosureFiberFinsets N G S).mpr ⟨hSE, hcl⟩
    exact ⟨⟨Finset.Subset.trans (matroidClosureFiber_subset N G S hf) hGF,
      (matroidClosureFiber_rank N G S hf).trans hGrank⟩, hcl⟩

/-- Finite rank bounds partition every actual flat's weighted powerset. -/
theorem matroidFlatWeight_eq_rankStrata {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    matroidFlatWeight N F =
      ∑ j ∈ Finset.range (matroidFinsetRank N F + 1),
        ∑ G ∈ (matroidRankFlatFinsets N j).filter (fun G => G ⊆ F),
          matroidClosureFiberPolynomial N G := by
  rw [← matroidWeightedPowerset_eq_flatWeight N F (matroidFlatFinset_subset_ground N F hF)]
  have hmap : ∀ S ∈ F.powerset,
      matroidFinsetRank N S ∈ Finset.range (matroidFinsetRank N F + 1) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (matroidFinsetRank_mono N S F (Finset.mem_powerset.mp hS)))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j hj
  exact matroidFlat_rankStratum_eq_sum_closureFibers N F hF j

theorem matroidClosureFinset_eq_self {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    matroidClosureFinset N F = F := by
  apply Finset.coe_injective
  simp only [matroidClosureFinset, Set.coe_toFinset, hF.closure]

theorem matroidLoopsFinset_isFlat {α : Type*} [Fintype α] (N : Matroid α) :
    N.IsFlat (N.loops.toFinset : Set α) := by
  rw [Set.coe_toFinset]
  exact N.isFlat_closure ∅

theorem matroidLoopsFinset_rank {α : Type*} [Fintype α] (N : Matroid α) :
    matroidFinsetRank N N.loops.toFinset = 0 := by
  simp only [matroidFinsetRank, Set.coe_toFinset, Matroid.eRk_loops, ENat.toNat_zero]

theorem matroidFlat_loopsFinset_subset {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) : N.loops.toFinset ⊆ F := by
  intro a ha
  exact hF.loops_subset (Set.mem_toFinset.mp ha)

theorem matroidRankFlatFinsets_zero {α : Type*} [Fintype α] (N : Matroid α) :
    matroidRankFlatFinsets N 0 = {N.loops.toFinset} := by
  ext F
  rw [mem_matroidRankFlatFinsets, Finset.mem_singleton]
  constructor
  · rintro ⟨hF, hr⟩
    have hs := (matroidFinsetRank_eq_zero_iff_subset_loops N F
      (matroidFlatFinset_subset_ground N F hF)).mp hr
    have he := N.closure_eq_loops_of_subset hs
    rw [hF.closure] at he
    apply Finset.coe_injective
    simpa only [Set.coe_toFinset] using he
  · intro h
    subst F
    exact ⟨matroidLoopsFinset_isFlat N, matroidLoopsFinset_rank N⟩

theorem matroidRankFlatFinsets_below_zero {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    (matroidRankFlatFinsets N 0).filter (fun G => G ⊆ F) = {N.loops.toFinset} := by
  rw [matroidRankFlatFinsets_zero]
  simp only [Finset.filter_singleton, ite_eq_left (matroidFlat_loopsFinset_subset N F hF)]

/-- Same-rank actual flats cannot be properly nested. -/
theorem matroidRankFlatFinsets_below_self {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α))
    (j : ℕ) (hr : matroidFinsetRank N F = j) :
    (matroidRankFlatFinsets N j).filter (fun G => G ⊆ F) = {F} := by
  ext G
  simp only [Finset.mem_filter, mem_matroidRankFlatFinsets, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hG, hGr⟩, hGF⟩
    have h := matroidClosureFinset_eq_flat_of_rank_eq N G F hF hGF (hGr.trans hr.symm)
    rwa [matroidClosureFinset_eq_self N G hG] at h
  · intro h
    subst G
    exact ⟨⟨hF, hr⟩, Finset.Subset.refl _⟩

def matroidLoopFiberPolynomial {α : Type*} [Fintype α] (N : Matroid α) : Polynomial ℚ :=
  matroidClosureFiberPolynomial N N.loops.toFinset

theorem matroidFlatWeight_rank_one {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : N.IsFlat (P : Set α))
    (hr : matroidFinsetRank N P = 1) :
    matroidFlatWeight N P = matroidLoopFiberPolynomial N + matroidClosureFiberPolynomial N P := by
  have h := matroidFlatWeight_eq_rankStrata N P hP
  rw [hr] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    matroidRankFlatFinsets_below_zero N P hP, matroidRankFlatFinsets_below_self N P hP 1 hr,
    Finset.sum_singleton, matroidLoopFiberPolynomial] using h

theorem matroidFlatWeight_rank_two {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : N.IsFlat (H : Set α))
    (hr : matroidFinsetRank N H = 2) :
    matroidFlatWeight N H = matroidLoopFiberPolynomial N +
      (∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
        matroidClosureFiberPolynomial N P) + matroidClosureFiberPolynomial N H := by
  have h := matroidFlatWeight_eq_rankStrata N H hH
  rw [hr] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    matroidRankFlatFinsets_below_zero N H hH, matroidRankFlatFinsets_below_self N H hH 2 hr,
    Finset.sum_singleton, matroidLoopFiberPolynomial] using h

def matroidRankStratumPolynomial {α : Type*} [Fintype α] (N : Matroid α) (j : ℕ) :
    Polynomial ℚ :=
  ∑ S ∈ N.E.toFinset.powerset.filter (fun S => matroidFinsetRank N S = j),
    (Polynomial.X : Polynomial ℚ) ^ (N.E.toFinset.card - S.card)

theorem matroidRankStratumPolynomial_eq_sum_closureFibers {α : Type*} [Fintype α]
    (N : Matroid α) (j : ℕ) :
    matroidRankStratumPolynomial N j =
      ∑ F ∈ matroidRankFlatFinsets N j, matroidClosureFiberPolynomial N F := by
  have hg : N.IsFlat (N.E.toFinset : Set α) := by
    rw [Set.coe_toFinset]
    exact Matroid.isFlat_iff_closure_eq.mpr N.closure_ground
  have h := matroidFlat_rankStratum_eq_sum_closureFibers N N.E.toFinset hg j
  have hf : (matroidRankFlatFinsets N j).filter (fun F => F ⊆ N.E.toFinset) =
      matroidRankFlatFinsets N j := by
    apply Finset.filter_eq_self.mpr
    intro F hF
    exact matroidFlatFinset_subset_ground N F ((mem_matroidRankFlatFinsets N j F).mp hF).1
  rw [hf] at h
  exact h

theorem matroidDualComplementRankLayer_eq_stratum {α : Type*} [Fintype α]
    (M : Matroid α) (j : ℕ) :
    matroidDualComplementRankLayer M j = matroidRankStratumPolynomial M✶ j := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  simp only [matroidDualComplementRankLayer, matroidDualRankLayerFinsets,
    matroidRankStratumPolynomial, hg]

theorem matroidRankStratumPolynomial_zero {α : Type*} [Fintype α] (N : Matroid α) :
    matroidRankStratumPolynomial N 0 = matroidLoopFiberPolynomial N := by
  rw [matroidRankStratumPolynomial_eq_sum_closureFibers, matroidRankFlatFinsets_zero]
  exact Finset.sum_singleton _ _

/-- The nonloop part of an actual rank-one flat is its canonical parallel class. -/
def matroidParallelClassOfFlat {α : Type*} [Fintype α] (N : Matroid α) (P : Finset α) :
    Finset α := P \ N.loops.toFinset

theorem matroidNonloop_closure_eq_rankOneFlat {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : N.IsFlat (P : Set α))
    (hr : matroidFinsetRank N P = 1) (e : α) (he : e ∈ P) (hn : N.IsNonloop e) :
    matroidClosureFinset N {e} = P := by
  apply matroidClosureFinset_eq_flat_of_rank_eq N {e} P hP
  · simpa only [Finset.singleton_subset_iff] using he
  · rw [hr]
    simp only [matroidFinsetRank, Finset.coe_singleton, hn.eRk_eq, ENat.toNat_one]

theorem matroidRankOneFlat_parallelClass_rep {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : N.IsFlat (P : Set α))
    (hr : matroidFinsetRank N P = 1) :
    ∃ e ∈ P, N.IsNonloop e ∧ matroidClosureFinset N {e} = P ∧
      matroidParallelClassOfFlat N P = matroidClosureFinset N {e} \ N.loops.toFinset := by
  have her : N.eRk (P : Set α) = 1 := by
    rw [← matroidFinsetRank_natCast N P, hr]
    rfl
  obtain ⟨e, he, hn, hs⟩ := (N.eRk_eq_one_iff hP.subset_ground).mp her
  have hc := matroidNonloop_closure_eq_rankOneFlat N P hP hr e he hn
  exact ⟨e, he, hn, hc, by rw [hc]; rfl⟩

theorem matroidFlat_card_eq_loops_add_nonloop_part {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α)) :
    F.card = N.loops.toFinset.card + (matroidParallelClassOfFlat N F).card := by
  have h := Finset.card_sdiff_add_card_eq_card (matroidFlat_loopsFinset_subset N F hF)
  unfold matroidParallelClassOfFlat
  omega

theorem matroidRankOneFlat_parallelClass_nonempty {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : N.IsFlat (P : Set α))
    (hr : matroidFinsetRank N P = 1) : (matroidParallelClassOfFlat N P).Nonempty := by
  obtain ⟨e, he, hn, hc, hclass⟩ := matroidRankOneFlat_parallelClass_rep N P hP hr
  refine ⟨e, Finset.mem_sdiff.mpr ⟨he, ?_⟩⟩
  intro hel
  exact hn.not_isLoop (Set.mem_toFinset.mp hel)

/-- Actual independent pairs determine a unique actual rank-two flat. -/
theorem matroidIndependentPair_unique_line {α : Type*} [Fintype α]
    (N : Matroid α) (e f : α) (hef : e ≠ f) (hI : N.Indep ({e, f} : Set α)) :
    ∃! H : Finset α, H ∈ matroidRankFlatFinsets N 2 ∧ ({e, f} : Finset α) ⊆ H := by
  have hcard : ({e, f} : Finset α).card = 2 := Finset.card_pair hef
  have hIfin : N.Indep (({e, f} : Finset α) : Set α) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hI
  have hr : matroidFinsetRank N {e, f} = 2 :=
    ((matroidFinsetRank_eq_card_iff N {e, f}).mpr hIfin).trans hcard
  have hSE : ({e, f} : Finset α) ⊆ N.E.toFinset :=
    fun a ha => Set.mem_toFinset.mpr (hIfin.subset_ground ha)
  refine ⟨matroidClosureFinset N {e, f}, ⟨?_, matroidSubset_closureFinset N _ hSE⟩, ?_⟩
  · apply (mem_matroidRankFlatFinsets N 2 _).mpr
    exact ⟨matroidClosureFinset_isFlat N _, (matroidClosureFinset_rank N _).trans hr⟩
  · intro H hH
    obtain ⟨hHflat, hHrank⟩ := (mem_matroidRankFlatFinsets N 2 H).mp hH.1
    exact (matroidClosureFinset_eq_flat_of_rank_eq N _ H hHflat hH.2 (hr.trans hHrank.symm)).symm

/-- The nonloop elements of any actual flat partition into its actual
rank-one parallel classes; their sizes therefore give the line mass. -/
theorem matroidFlat_card_eq_loops_add_parallelClasses {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : N.IsFlat (H : Set α)) :
    H.card = N.loops.toFinset.card +
      ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
        (matroidParallelClassOfFlat N P).card := by
  have hmap : ∀ e ∈ H \ N.loops.toFinset,
      matroidClosureFinset N {e} ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H) := by
    intro e he
    obtain ⟨heH, heL⟩ := Finset.mem_sdiff.mp he
    have heE := hH.subset_ground heH
    have hn : N.IsNonloop e := (Matroid.not_isLoop_iff heE).mp
      (fun hel => heL (Set.mem_toFinset.mpr hel))
    apply Finset.mem_filter.mpr
    refine ⟨(mem_matroidRankFlatFinsets N 1 _).mpr ⟨matroidClosureFinset_isFlat N _, ?_⟩,
      matroidClosureFinset_subset_flat N _ H hH (by simpa only [Finset.singleton_subset_iff] using heH)⟩
    rw [matroidClosureFinset_rank]
    simp only [matroidFinsetRank, Finset.coe_singleton, hn.eRk_eq, ENat.toNat_one]
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hsum : (H \ N.loops.toFinset).card =
      ∑ P ∈ (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H),
        (matroidParallelClassOfFlat N P).card := by
    rw [hcard]
    apply Finset.sum_congr rfl
    intro P hP
    obtain ⟨hPr, hPH⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPf, hP1⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hPr
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, matroidParallelClassOfFlat]
    constructor
    · rintro ⟨⟨heH, heL⟩, hecl⟩
      have heE : e ∈ N.E.toFinset := Set.mem_toFinset.mpr (hH.subset_ground heH)
      have hc := matroidSubset_closureFinset N {e} (by simpa only [Finset.singleton_subset_iff] using heE)
      exact ⟨hecl ▸ hc (by simp), heL⟩
    · rintro ⟨heP, heL⟩
      have heE := hPf.subset_ground heP
      have hn : N.IsNonloop e := (Matroid.not_isLoop_iff heE).mp
        (fun hel => heL (Set.mem_toFinset.mpr hel))
      exact ⟨⟨hPH heP, heL⟩, matroidNonloop_closure_eq_rankOneFlat N P hPf hP1 e heP hn⟩
  rw [matroidFlat_card_eq_loops_add_nonloop_part N H hH]
  exact congrArg (fun k => N.loops.toFinset.card + k) hsum

/-- Distinct actual parallel-class points determine a unique actual line.
Both existence and uniqueness follow from matroid independence and closure. -/
theorem matroidDistinctRankOneFlats_unique_line {α : Type*} [Fintype α]
    (N : Matroid α) (P Q : Finset α)
    (hP : P ∈ matroidRankFlatFinsets N 1) (hQ : Q ∈ matroidRankFlatFinsets N 1)
    (hPQ : P ≠ Q) :
    ∃! H : Finset α, H ∈ matroidRankFlatFinsets N 2 ∧ P ⊆ H ∧ Q ⊆ H := by
  obtain ⟨hPf, hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
  obtain ⟨hQf, hQr⟩ := (mem_matroidRankFlatFinsets N 1 Q).mp hQ
  obtain ⟨e, he, hne, hce, hclassP⟩ := matroidRankOneFlat_parallelClass_rep N P hPf hPr
  obtain ⟨f, hf, hnf, hcf, hclassQ⟩ := matroidRankOneFlat_parallelClass_rep N Q hQf hQr
  have hfP : f ∉ P := by
    intro h
    have hc := matroidNonloop_closure_eq_rankOneFlat N P hPf hPr f h hnf
    exact hPQ (hc.symm.trans hcf)
  have hfcl : f ∉ N.closure ({e} : Set α) := by
    intro h
    have hm : f ∈ matroidClosureFinset N {e} := by
      simpa only [matroidClosureFinset, Finset.coe_singleton] using Set.mem_toFinset.mpr h
    rw [hce] at hm
    exact hfP hm
  have hfe : f ≠ e := fun h => hfP (h ▸ he)
  have hI : N.Indep ({f, e} : Set α) :=
    hne.indep.insert_indep_iff.mpr (Or.inl ⟨hnf.mem_ground, hfcl⟩)
  obtain ⟨H, hH, huniq⟩ := matroidIndependentPair_unique_line N f e hfe hI
  have hHf := ((mem_matroidRankFlatFinsets N 2 H).mp hH.1).1
  refine ⟨H, ⟨hH.1, ?_, ?_⟩, ?_⟩
  · rw [← hce]
    apply matroidClosureFinset_subset_flat N {e} H hHf
    exact Finset.singleton_subset_iff.mpr (hH.2 (by simp))
  · rw [← hcf]
    apply matroidClosureFinset_subset_flat N {f} H hHf
    exact Finset.singleton_subset_iff.mpr (hH.2 (by simp))
  · intro K hK
    apply huniq K
    refine ⟨hK.1, ?_⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h
    · exact h ▸ hK.2.2 hf
    · exact h ▸ hK.2.1 he

end

end DaisyRips
