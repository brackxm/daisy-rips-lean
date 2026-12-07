/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankTwo.GlobalMinimum
import DaisyRips.Matroid.GroundIso

open Set Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

def matroidNonloopPairsIndependent {α : Type*} (N : Matroid α) : Prop :=
  ∀ e f, N.IsNonloop e → N.IsNonloop f → e ≠ f → N.Indep {e, f}

theorem matroidCapOne_nonloopPairs {α : Type*} [Fintype α]
    (N : Matroid α) (hcap : matroidMaxParallelClassSize N = 1) :
    matroidNonloopPairsIndependent N := by
  intro e f he hf hef
  by_contra hdep
  have hcl := (he.closure_eq_closure_iff_eq_or_dep hf).mpr (Or.inr hdep)
  let P := matroidClosureFinset N {e}
  have hP : P ∈ matroidRankFlatFinsets N 1 := by
    apply (mem_matroidRankFlatFinsets N 1 P).mpr
    refine ⟨matroidClosureFinset_isFlat N _, ?_⟩
    rw [matroidClosureFinset_rank]
    simp only [matroidFinsetRank, Finset.coe_singleton, he.eRk_eq, ENat.toNat_one]
  have hcard := Finset.le_sup (f := fun Q => (matroidParallelClassOfFlat N Q).card) hP
  change (matroidParallelClassOfFlat N P).card ≤ matroidMaxParallelClassSize N at hcard
  rw [hcap] at hcard
  have heP : e ∈ matroidParallelClassOfFlat N P := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Set.mem_toFinset.mpr ?_, fun h => he.not_isLoop (Set.mem_toFinset.mp h)⟩
    simp only [Finset.coe_singleton]
    exact N.mem_closure_self e
  have hfP : f ∈ matroidParallelClassOfFlat N P := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Set.mem_toFinset.mpr ?_, fun h => hf.not_isLoop (Set.mem_toFinset.mp h)⟩
    simp only [Finset.coe_singleton]
    rw [hcl]
    exact N.mem_closure_self f
  exact hef ((Finset.card_le_one.mp hcard) e heP f hfP)

theorem matroidNonloopPairs_capOne {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) (hp : matroidNonloopPairsIndependent N) :
    matroidMaxParallelClassSize N = 1 := by
  have hpos := matroidMaxParallelClassSize_rank_two_pos N hr
  have hle : matroidMaxParallelClassSize N ≤ 1 := by
    unfold matroidMaxParallelClassSize
    apply Finset.sup_le
    intro P hP
    obtain ⟨hPf, hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra hef
    obtain ⟨heP, heL⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hfP, hfL⟩ := Finset.mem_sdiff.mp hf
    have hen : N.IsNonloop e := (Matroid.not_isLoop_iff (hPf.subset_ground heP)).mp
      (fun h => heL (Set.mem_toFinset.mpr h))
    have hfn : N.IsNonloop f := (Matroid.not_isLoop_iff (hPf.subset_ground hfP)).mp
      (fun h => hfL (Set.mem_toFinset.mpr h))
    have hI := hp e f hen hfn hef
    have hb := hI.encard_le_eRk_of_subset (show ({e, f} : Set α) ⊆ (P : Set α) by
      intro x hx; rcases hx with rfl | hx; exact heP; simpa using hx ▸ hfP)
    have hrank : N.eRk (P : Set α) = 1 := by
      rw [← matroidFinsetRank_natCast N P, hPr]
      rfl
    rw [hrank] at hb
    simp [Set.encard_pair hef] at hb
  omega

theorem matroidRankTwoSingleton_indep_iff {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) (hp : matroidNonloopPairsIndependent N) (I : Set α) :
    N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 2 := by
  constructor
  · intro hI
    refine ⟨?_, ?_⟩
    · intro e he
      exact ⟨hI.subset_ground he, fun h => (Set.disjoint_left.mp hI.disjoint_loops) he h⟩
    · have h := hI.encard_le_eRank
      rw [hr, ← (Set.toFinite I).cast_ncard_eq] at h
      exact_mod_cast h
  · rintro ⟨hsub, hcard⟩
    have hn (e : α) (he : e ∈ I) : N.IsNonloop e :=
      (Matroid.not_isLoop_iff (hsub he).1).mp (hsub he).2
    by_cases h0 : I.ncard = 0
    · rw [(Set.ncard_eq_zero).mp h0]
      exact N.empty_indep
    by_cases h1 : I.ncard = 1
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
      exact (hn e (by simp)).indep
    have h2 : I.ncard = 2 := by omega
    obtain ⟨e, f, hef, rfl⟩ := Set.ncard_eq_two.mp h2
    exact hp e f (hn e (by simp)) (hn f (by simp)) hef

theorem MatroidGroundIso.nonloop_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) (x : M.E) :
    M.IsNonloop x.1 ↔ N.IsNonloop (e.toEquiv x).1 := by
  have h := e.indep_iff ({x} : Set M.E)
  simpa only [Matroid.restrictSubtype_indep_iff, Set.image_singleton, Matroid.indep_singleton] using h

theorem MatroidGroundIso.pair_indep_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) (x y : M.E) :
    M.Indep ({x.1, y.1} : Set α) ↔ N.Indep ({(e.toEquiv x).1, (e.toEquiv y).1} : Set β) := by
  have h := e.indep_iff ({x, y} : Set M.E)
  simpa only [Matroid.restrictSubtype_indep_iff, Set.image_insert_eq, Set.image_singleton] using h

theorem MatroidGroundIso.nonloopPairs_of_target {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) (hN : matroidNonloopPairsIndependent N) :
    matroidNonloopPairsIndependent M := by
  intro a b ha hb hab
  let x : M.E := ⟨a, ha.mem_ground⟩
  let y : M.E := ⟨b, hb.mem_ground⟩
  apply (e.pair_indep_iff x y).mpr
  apply hN _ _ ((e.nonloop_iff x).mp ha) ((e.nonloop_iff y).mp hb)
  intro he
  apply hab
  exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext he))

/-- A genuine ground partition: actual nonloops first, actual loops second. -/
def matroidLoopSplitEquiv {α : Type*} (N : Matroid α) :
    ↥(N.E \ N.loops) ⊕ ↥N.loops ≃ N.E where
  toFun := Sum.elim (fun x => ⟨x.1, x.2.1⟩) (fun x => ⟨x.1, N.loops_subset_ground x.2⟩)
  invFun x := if hx : x.1 ∈ N.loops then Sum.inr ⟨x.1, hx⟩ else Sum.inl ⟨x.1, x.2, hx⟩
  left_inv x := by
    cases x with
    | inl x => simp [x.2.2]
    | inr x => simp [x.2]
  right_inv x := by
    dsimp
    split <;> rfl

def matroidLoopPartitionEquiv {α β : Type*} [Fintype α] [Fintype β]
    (N : Matroid α) (K : Matroid β)
    (hP : (N.E \ N.loops).ncard = (K.E \ K.loops).ncard)
    (hL : N.loops.ncard = K.loops.ncard) : N.E ≃ K.E :=
  let ep : ↥(N.E \ N.loops) ≃ ↥(K.E \ K.loops) := Fintype.equivOfCardEq (by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hP)
  let el : N.loops ≃ K.loops := Fintype.equivOfCardEq (by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hL)
  (matroidLoopSplitEquiv N).symm.trans ((Equiv.sumCongr ep el).trans (matroidLoopSplitEquiv K))

theorem matroidLoopPartitionEquiv_nonloop_iff {α β : Type*} [Fintype α] [Fintype β]
    (N : Matroid α) (K : Matroid β)
    (hP : (N.E \ N.loops).ncard = (K.E \ K.loops).ncard)
    (hL : N.loops.ncard = K.loops.ncard) (x : N.E) :
    x.1 ∉ N.loops ↔ (matroidLoopPartitionEquiv N K hP hL x).1 ∉ K.loops := by
  let ep : ↥(N.E \ N.loops) ≃ ↥(K.E \ K.loops) := Fintype.equivOfCardEq (by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hP)
  let el : N.loops ≃ K.loops := Fintype.equivOfCardEq (by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hL)
  change x.1 ∉ N.loops ↔
    (((matroidLoopSplitEquiv N).symm.trans ((Equiv.sumCongr ep el).trans
      (matroidLoopSplitEquiv K))) x).1 ∉ K.loops
  obtain ⟨y, rfl⟩ := (matroidLoopSplitEquiv N).surjective x
  cases y with
  | inl y =>
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
    exact iff_of_true y.2.2 (ep y).2.2
  | inr y =>
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
    exact iff_of_false (not_not_intro y.2) (not_not_intro (el y).2)

theorem matroidRankTwoSingleton_ground_indep_iff {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) (hcap : matroidMaxParallelClassSize N = 1)
    (I : Set N.E) :
    (N.restrictSubtype N.E).Indep I ↔ (∀ x ∈ I, x.1 ∉ N.loops) ∧ I.ncard ≤ 2 := by
  rw [Matroid.restrictSubtype_indep_iff, matroidRankTwoSingleton_indep_iff N hr
    (matroidCapOne_nonloopPairs N hcap), Set.ncard_image_of_injective I Subtype.val_injective]
  constructor
  · rintro ⟨hI, hc⟩
    exact ⟨fun x hx => (hI ⟨x, hx, rfl⟩).2, hc⟩
  · rintro ⟨hI, hc⟩
    refine ⟨?_, hc⟩
    rintro e ⟨x, hx, rfl⟩
    exact ⟨x.2, hI x hx⟩

/-- Matching actual nonloop/loop masses constructs an actual ground isomorphism
between rank-two matroids with singleton actual parallel classes. -/
def matroidRankTwoSingleton_groundIso {α β : Type*} [Fintype α] [Fintype β]
    (N : Matroid α) (K : Matroid β) (hNr : N.eRank = 2) (hKr : K.eRank = 2)
    (hNc : matroidMaxParallelClassSize N = 1) (hKc : matroidMaxParallelClassSize K = 1)
    (hP : (N.E \ N.loops).ncard = (K.E \ K.loops).ncard)
    (hL : N.loops.ncard = K.loops.ncard) : MatroidGroundIso N K :=
  MatroidGroundIso.ofIndepEquiv N K (matroidLoopPartitionEquiv N K hP hL) (by
    intro I
    rw [matroidRankTwoSingleton_ground_indep_iff N hNr hNc,
      matroidRankTwoSingleton_ground_indep_iff K hKr hKc,
      Set.ncard_image_of_injective I (matroidLoopPartitionEquiv N K hP hL).injective]
    simp only [Set.forall_mem_image, ← matroidLoopPartitionEquiv_nonloop_iff])

end

end DaisyRips
