/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.SingletonMinimum

open Set Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A line's weighted class mass counts exactly its nonloop elements. -/
theorem matroidLineClassMass_eq_nonloop_card {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    matroidLineClassMass N H = (H \ N.loops.toFinset).card := by
  have hf := ((mem_matroidRankFlatFinsets N 2 H).mp hH).1
  have hc := matroidFlat_card_eq_loops_add_nonloop_part N H hf
  have hs := matroidFlat_card_eq_loops_add_parallelClasses N H hf
  have hd : matroidParallelClassOfFlat N H = H \ N.loops.toFinset := by
    ext x
    simp [matroidParallelClassOfFlat]
  rw [hd] at hc
  change H.card = N.loops.toFinset.card + matroidLineClassMass N H at hs
  omega

/-- Rank three and dual line mass at most two force uniform independence on
actual nonloops. Loops and absent ambient elements are excluded by support. -/
theorem matroidRankThree_cap_two_indep_iff {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 3)
    (hc : (matroidRankFlatFinsets N 2).sup (matroidLineClassMass N) ≤ 2) (I : Set α) :
    N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 3 := by
  constructor
  · intro hI
    refine ⟨fun x hx => ⟨hI.subset_ground hx, fun h => (Set.disjoint_left.mp hI.disjoint_loops) hx h⟩, ?_⟩
    have h := hI.encard_le_eRank
    rw [hr, ← (Set.toFinite I).cast_ncard_eq] at h
    exact_mod_cast h
  · rintro ⟨hsub, hcard⟩
    have hn x (hx : x ∈ I) : N.IsNonloop x :=
      (Matroid.not_isLoop_iff (hsub hx).1).mp (hsub hx).2
    have hline H (hH : H ∈ matroidRankFlatFinsets N 2) : matroidLineClassMass N H ≤ 2 :=
      (Finset.le_sup (f := matroidLineClassMass N) hH).trans hc
    have hpairs : matroidNonloopPairsIndependent N := by
      apply matroidCapOne_nonloopPairs
      have hle : matroidMaxParallelClassSize N ≤ 1 := by
        apply Finset.sup_le
        intro P hP
        obtain ⟨Q,hQ,hQP⟩ := Finset.exists_mem_ne (s := matroidRankFlatFinsets N 1)
          (by have h := matroidRankThree_point_count_ge_two N hr; omega) P
        have h := matroidClass_pair_mass_le_cap N 2 hline P Q hP hQ hQP.symm
        have hQpos := matroidParallelClass_card_pos N Q hQ
        omega
      have hpos : 1 ≤ matroidMaxParallelClassSize N := by
        obtain ⟨P,hP⟩ := Finset.card_pos.mp (by
          have h := matroidRankThree_point_count_ge_two N hr
          omega : 0 < (matroidRankFlatFinsets N 1).card)
        exact (matroidParallelClass_card_pos N P hP).trans
          (Finset.le_sup (f := fun P => (matroidParallelClassOfFlat N P).card) hP)
      omega
    by_cases h0 : I.ncard = 0
    · rw [(Set.ncard_eq_zero).mp h0]
      exact N.empty_indep
    by_cases h1 : I.ncard = 1
    · obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp h1
      exact (hn x (by simp)).indep
    by_cases h2 : I.ncard = 2
    · obtain ⟨x,y,hxy,rfl⟩ := Set.ncard_eq_two.mp h2
      exact hpairs x y (hn x (by simp)) (hn y (by simp)) hxy
    have h3 : I.ncard = 3 := by omega
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Set.ncard_eq_three.mp h3
    have hyzI : N.Indep ({y,z} : Set α) := hpairs y z (hn y (by simp)) (hn z (by simp)) hyz
    by_contra hdep
    have hxcl : x ∈ N.closure ({y,z} : Set α) := by
      by_contra hx
      exact hdep (hyzI.insert_indep_iff.mpr (Or.inl ⟨(hn x (by simp)).mem_ground, hx⟩))
    obtain ⟨H,hH,_⟩ := matroidIndependentPair_unique_line N y z hyz hyzI
    have hHf := ((mem_matroidRankFlatFinsets N 2 H).mp hH.1).1
    have hsubH : ({y,z} : Set α) ⊆ H := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using (show
        (({y,z} : Finset α) : Set α) ⊆ H from hH.2)
    have hxH : x ∈ H := by
      have h := N.closure_mono hsubH hxcl
      rwa [hHf.closure] at h
    have hxyz : ({x,y,z} : Finset α) ⊆ H \ N.loops.toFinset := by
      intro w hw
      have hw' : w ∈ ({x,y,z} : Set α) := by simpa only [Finset.coe_insert, Finset.coe_singleton] using
        (show w ∈ (({x,y,z} : Finset α) : Set α) from hw)
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, fun hl => (hn w hw').not_isLoop (Set.mem_toFinset.mp hl)⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hxH
      · exact hH.2 hw
    have hle := Finset.card_le_card hxyz
    have hcard : ({x,y,z} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
    have hmass := hline H hH.1
    rw [matroidLineClassMass_eq_nonloop_card N H hH.1] at hmass
    omega

/-- Independence of every nonloop subset with at most three elements forces
line mass at most two. Any third nonloop in a rank-two flat gives a contradiction. -/
theorem matroidLineCap_le_two_of_nonloop_indep {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 3 → N.Indep I) :
    (matroidRankFlatFinsets N 2).sup (matroidLineClassMass N) ≤ 2 := by
  apply Finset.sup_le
  intro H hH
  rw [matroidLineClassMass_eq_nonloop_card N H hH]
  by_contra! hgt
  obtain ⟨T,hTH,hTc⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (H \ N.loops.toFinset).card)
  have hf := ((mem_matroidRankFlatFinsets N 2 H).mp hH).1
  have hr := ((mem_matroidRankFlatFinsets N 2 H).mp hH).2
  have hTsub : (T : Set α) ⊆ N.E \ N.loops := by
    intro x hx
    obtain ⟨hxH,hxL⟩ := Finset.mem_sdiff.mp (hTH hx)
    exact ⟨hf.subset_ground hxH, fun h => hxL (Set.mem_toFinset.mpr h)⟩
  have hTnat : (T : Set α).ncard = 3 := by simpa using hTc
  have hTi := hI T hTsub hTnat.le
  have hb := hTi.encard_le_eRk_of_subset (show (T : Set α) ⊆ H from
    fun x hx => (Finset.mem_sdiff.mp (hTH hx)).1)
  rw [← matroidFinsetRank_natCast N H, hr, ← T.finite_toSet.cast_ncard_eq, hTnat] at hb
  norm_num at hb

private theorem ground_indep_of_ambient_criterion {α : Type*} [Fintype α]
    (N : Matroid α) (hN : ∀ I : Set α, N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 3)
    (I : Set N.E) :
    (N.restrictSubtype N.E).Indep I ↔ (∀ x ∈ I, x.1 ∉ N.loops) ∧ I.ncard ≤ 3 := by
  rw [Matroid.restrictSubtype_indep_iff, hN, Set.ncard_image_of_injective I Subtype.val_injective]
  constructor
  · rintro ⟨hI,hc⟩
    exact ⟨fun x hx => (hI ⟨x,hx,rfl⟩).2,hc⟩
  · rintro ⟨hI,hc⟩
    refine ⟨?_,hc⟩
    rintro x ⟨y,hy,rfl⟩
    exact ⟨y.2,hI y hy⟩

private theorem representative_indep_criterion (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankThreeLoopRepresentative k ell).Indep I ↔
      I ⊆ (matroidRankThreeLoopRepresentative k ell).E \ (matroidRankThreeLoopRepresentative k ell).loops ∧
        I.ncard ≤ 3 := by
  rw [matroidRankThreeLoopRepresentative_indep_iff]
  have h : (matroidRankThreeLoopRepresentative k ell).E \ (matroidRankThreeLoopRepresentative k ell).loops =
      Sum.inl '' Set.univ := by
    rw [matroidRankThreeLoopRepresentative_ground, matroidRankThreeLoopRepresentative_loops]
    ext x
    cases x <;> simp
  rw [h]

/-- A cap-two matroid's dual is isomorphic on actual grounds to the rank-three
uniform/loop sum. Dualizing yields the literal primal candidate. -/
def matroidCorankThreeCapTwo_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = 2) :
    MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g) := by
  let n := M.E.toFinset.card
  let K := matroidRankThreeLoopRepresentative (g + 2) (n - g - 2)
  have hn := (matroidCorankThree_actual_cap_data M hr g hG).2
  rw [hcap] at hn
  have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hkg : K.E.ncard = (g + 2) + (n - g - 2) := by simp [K]
  have hkl : K.loops.ncard = n - g - 2 := by
    rw [Set.ncard_eq_toFinset_card']
    exact matroidRankThreeLoopRepresentative_loop_card _ _
  have hL : M✶.loops.ncard = K.loops.ncard := by
    rw [hkl, Set.ncard_eq_toFinset_card']
    dsimp only [n]
    omega
  have hP : (M✶.E \ M✶.loops).ncard = (K.E \ K.loops).ncard := by
    rw [Set.ncard_sdiff M✶.loops_subset_ground, Set.ncard_sdiff K.loops_subset_ground,
      hkg, ← hL, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', hground]
    dsimp only [n]
    omega
  let e := matroidLoopPartitionEquiv M✶ K hP hL
  have ed : MatroidGroundIso M✶ K := MatroidGroundIso.ofIndepEquiv M✶ K e (by
    intro I
    rw [ground_indep_of_ambient_criterion M✶ (matroidRankThree_cap_two_indep_iff M✶ hr hcap.le),
      ground_indep_of_ambient_criterion K (representative_indep_criterion _ _),
      Set.ncard_image_of_injective I e.injective]
    dsimp only [e]
    simp only [Set.forall_mem_image, ← matroidLoopPartitionEquiv_nonloop_iff M✶ K hP hL])
  have heq : K✶ = matroidCorankThreeCandidate n g := by
    dsimp only [K]
    rw [← matroidCorankThreeCandidate_dual n g hg, Matroid.dual_dual]
  have ep := ed.dual
  rw [Matroid.dual_dual, heq] at ep
  exact ep

private theorem nonloop_indep_of_groundIso {α β : Type*} [Fintype α] [Fintype β]
    {N : Matroid α} {K : Matroid β} (e : MatroidGroundIso N K)
    (hK : ∀ I : Set β, K.Indep I ↔ I ⊆ K.E \ K.loops ∧ I.ncard ≤ 3)
    (I : Set α) (hI : I ⊆ N.E \ N.loops) (hc : I.ncard ≤ 3) : N.Indep I := by
  let J : Set N.E := Subtype.val ⁻¹' I
  have hJ : Subtype.val '' J = I := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,(hI hx).1⟩,hx,rfl⟩
  have hJc := Set.ncard_image_of_injective J Subtype.val_injective
  rw [hJ] at hJc
  have h := e.indep_iff J
  rw [Matroid.restrictSubtype_indep_iff, hJ] at h
  apply h.mpr
  rw [ground_indep_of_ambient_criterion K hK]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hnx : N.IsNonloop x.1 := (Matroid.not_isLoop_iff x.2).mp (hI hx).2
    exact ((e.nonloop_iff x).mp hnx).not_isLoop
  · rwa [Set.ncard_image_of_injective J e.toEquiv.injective, ← hJc]

/-- Ground isomorphism to the literal candidate is equivalent to cap two;
this classification has no comparison-scope assumption. -/
theorem matroidCorankThree_cap_two_iff_candidate_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) :
    (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = 2 ↔
      Nonempty (MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g)) := by
  constructor
  · intro hcap
    exact ⟨matroidCorankThreeCapTwo_groundIso M hr g hg hG hcap⟩
  · rintro ⟨e⟩
    have ed := e.dual
    rw [matroidCorankThreeCandidate_dual _ g hg] at ed
    exact le_antisymm (matroidLineCap_le_two_of_nonloop_indep M✶
      (nonloop_indep_of_groundIso ed (representative_indep_criterion _ _)))
      (matroidCorankThree_actual_cap_data M hr g hG).1

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- The proved sphere minimum, with equality classified by actual ground
isomorphism in the same scope as the original comparison. -/
theorem matroidSphereCount_corank_three_candidate_iso_minimum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hscope : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) ≤ 4 ∨
      ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) : ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g))) := by
  have h := matroidSphereCount_corank_three_candidate_minimum M hr g hg hG hscope
  exact ⟨h.1, h.2.trans (matroidCorankThree_cap_two_iff_candidate_groundIso M hr g (by omega) hG)⟩

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_iso_minimum
    {α : Type} [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞))
    (hscope : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) ≤ 4 ∨
      ∀ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card = 1) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))) : ℚ) ≤
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) ∧
    ((Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))) : ℚ) ↔
      Nonempty (MatroidGroundIso M (matroidCorankThreeCandidate M.E.toFinset.card g))) := by
  have h := matroidScaleTwoRipsIntegralH3_finrank_corank_three_candidate_minimum M hr g hg hG hscope
  exact ⟨h.1, h.2.trans (matroidCorankThree_cap_two_iff_candidate_groundIso M hr g (by omega) hG)⟩

end
end DaisyRips
