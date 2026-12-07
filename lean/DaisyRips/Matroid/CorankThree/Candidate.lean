/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.CandidateGaps
import DaisyRips.Matroid.UniformFreeRepresentative

open Set Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

def matroidRankThreeLoopRepresentative (k ell : ℕ) : Matroid (Fin k ⊕ Fin ell) :=
  (finiteUniformMatroid 3 (Set.univ:Set (Fin k))).sum (Matroid.loopyOn Set.univ)

def matroidCorankThreeCandidate (n g : ℕ) : Matroid (Fin (g+2) ⊕ Fin (n-g-2)) :=
  (finiteUniformMatroid (g-1) (Set.univ:Set (Fin (g+2)))).sum (Matroid.freeOn Set.univ)

@[simp] theorem matroidRankThreeLoopRepresentative_ground (k ell : ℕ) :
    (matroidRankThreeLoopRepresentative k ell).E=Set.univ := by
  ext x
  cases x <;> simp [matroidRankThreeLoopRepresentative,Matroid.sum_ground]

theorem matroidRankThreeLoopRepresentative_rank (k ell : ℕ) (hk : 3≤k) :
    (matroidRankThreeLoopRepresentative k ell).eRank=3 := by
  rw [matroidRankThreeLoopRepresentative,matroidSum_loopy_eRank,
    finiteUniformMatroid_eRank 3 Set.univ (by simpa using hk)]
  norm_num

theorem matroidRankThreeLoopRepresentative_nonloop_iff (k ell : ℕ) (x : Fin k ⊕ Fin ell) :
    (matroidRankThreeLoopRepresentative k ell).IsNonloop x ↔ x∈Sum.inl '' Set.univ := by
  rw [←Matroid.indep_singleton]
  cases x <;> simp [matroidRankThreeLoopRepresentative,Matroid.sum_indep_iff,
    finiteUniformMatroid_indep_iff,Matroid.loopyOn_indep_iff,Set.preimage]

theorem matroidRankThreeLoopRepresentative_loops (k ell : ℕ) :
    (matroidRankThreeLoopRepresentative k ell).loops=Sum.inr '' Set.univ := by
  ext x
  have he : x∈(matroidRankThreeLoopRepresentative k ell).E := by simp
  have h:=not_congr ((Matroid.not_isLoop_iff he).trans
    (matroidRankThreeLoopRepresentative_nonloop_iff k ell x))
  cases x <;> simpa [Matroid.isLoop_iff] using h

theorem matroidRankThreeLoopRepresentative_loop_card (k ell : ℕ) :
    (matroidRankThreeLoopRepresentative k ell).loops.toFinset.card=ell := by
  rw [←Set.ncard_eq_toFinset_card',matroidRankThreeLoopRepresentative_loops,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  simp

/-- The low-rank independence predicate is derived from the literal uniform
and loopy direct-sum construction. -/
theorem matroidRankThreeLoopRepresentative_indep_iff (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankThreeLoopRepresentative k ell).Indep I ↔
      I⊆Sum.inl '' Set.univ ∧ I.ncard≤3 := by
  have hi (hI : I⊆Sum.inl '' (Set.univ:Set (Fin k))) :
      Sum.inl '' (Sum.inl ⁻¹' I:Set (Fin k))=I := by
    ext x
    cases x with
    | inl x => simp
    | inr x =>
      have hx : Sum.inr x∉I := by
        intro hx
        obtain ⟨y,_,hy⟩:=hI hx
        cases hy
      simp [hx]
  have hr : Sum.inr ⁻¹' I= (∅:Set (Fin ell)) ↔ I⊆Sum.inl '' (Set.univ:Set (Fin k)) := by
    constructor
    · intro he x hx
      cases x with
      | inl x => simp
      | inr x =>
        have hm : x∈Sum.inr ⁻¹' I:=hx
        rw [he] at hm
        exact False.elim hm
    · intro he
      ext x
      simp only [Set.mem_preimage,Set.mem_empty_iff_false,iff_false]
      intro hx
      obtain ⟨y,_,hy⟩:=he hx
      cases hy
  rw [matroidRankThreeLoopRepresentative,Matroid.sum_indep_iff,finiteUniformMatroid_indep_iff,
    Matroid.loopyOn_indep_iff]
  simp only [Set.subset_univ,true_and]
  constructor
  · rintro ⟨hc,hR⟩
    have hS:=hr.mp hR
    refine ⟨hS,?_⟩
    rw [←hi hS,Set.ncard_image_of_injective _ Sum.inl_injective]
    exact hc
  · rintro ⟨hS,hc⟩
    refine ⟨?_,hr.mpr hS⟩
    rwa [←hi hS,Set.ncard_image_of_injective _ Sum.inl_injective] at hc

/-- Pair independence forces every actual rank-one class to be a singleton,
without assuming the ambient matroid has rank two. -/
theorem matroidNonloopPairs_class_card_one {α : Type*} [Fintype α]
    (N : Matroid α) (hp : matroidNonloopPairsIndependent N)
    (P : Finset α) (hP : P∈matroidRankFlatFinsets N 1) :
    (matroidParallelClassOfFlat N P).card=1 := by
  have hpos:=matroidParallelClass_card_pos N P hP
  obtain ⟨hPf,hPr⟩:=(mem_matroidRankFlatFinsets N 1 P).mp hP
  have hle : (matroidParallelClassOfFlat N P).card≤1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra hef
    obtain ⟨heP,heL⟩:=Finset.mem_sdiff.mp he
    obtain ⟨hfP,hfL⟩:=Finset.mem_sdiff.mp hf
    have hen : N.IsNonloop e := (Matroid.not_isLoop_iff (hPf.subset_ground heP)).mp
      (fun h=>heL (Set.mem_toFinset.mpr h))
    have hfn : N.IsNonloop f := (Matroid.not_isLoop_iff (hPf.subset_ground hfP)).mp
      (fun h=>hfL (Set.mem_toFinset.mpr h))
    have hI:=hp e f hen hfn hef
    have hb:=hI.encard_le_eRk_of_subset (show ({e,f}:Set α)⊆(P:Set α) by
      intro x hx; rcases hx with rfl|hx; exact heP; simpa using hx ▸ hfP)
    have hrank : N.eRk (P:Set α)=1 := by rw [←matroidFinsetRank_natCast N P,hPr]; rfl
    rw [hrank] at hb
    simp [Set.encard_pair hef] at hb
  omega

theorem matroidRankThreeLoopRepresentative_pairs (k ell : ℕ) :
    matroidNonloopPairsIndependent (matroidRankThreeLoopRepresentative k ell) := by
  intro e f he hf hef
  rw [matroidRankThreeLoopRepresentative_indep_iff]
  refine ⟨?_,by simp [Set.ncard_pair hef]⟩
  exact Set.insert_subset ((matroidRankThreeLoopRepresentative_nonloop_iff k ell e).mp he)
    (Set.singleton_subset_iff.mpr ((matroidRankThreeLoopRepresentative_nonloop_iff k ell f).mp hf))

theorem matroidRankThreeLoopRepresentative_line_mass (k ell : ℕ) (_hk : 3≤k)
    (H : Finset (Fin k ⊕ Fin ell)) (hH : H∈matroidRankFlatFinsets (matroidRankThreeLoopRepresentative k ell) 2) :
    matroidLineClassMass (matroidRankThreeLoopRepresentative k ell) H=2 ∧
      (matroidPointsOnLine (matroidRankThreeLoopRepresentative k ell) H).card=2 := by
  let N:=matroidRankThreeLoopRepresentative k ell
  have hHf:=((mem_matroidRankFlatFinsets N 2 H).mp hH).1
  have hHrank:=((mem_matroidRankFlatFinsets N 2 H).mp hH).2
  have hcard : (H\N.loops.toFinset).card≤2 := by
    by_contra hh
    obtain ⟨T,hTH,hTcard⟩:=Finset.exists_subset_card_eq (by omega : 3≤(H\N.loops.toFinset).card)
    have hTI : N.Indep (T:Set (Fin k ⊕ Fin ell)) := by
      rw [matroidRankThreeLoopRepresentative_indep_iff]
      refine ⟨?_,by simpa using hTcard.le⟩
      intro x hx
      obtain ⟨hxH,hxL⟩:=Finset.mem_sdiff.mp (hTH hx)
      have hn : N.IsNonloop x := (Matroid.not_isLoop_iff (hHf.subset_ground hxH)).mp
        (fun h=>hxL (Set.mem_toFinset.mpr h))
      exact (matroidRankThreeLoopRepresentative_nonloop_iff k ell x).mp hn
    have hb:=hTI.encard_le_eRk_of_subset (show (T:Set (Fin k ⊕ Fin ell))⊆H from
      fun x hx=>(Finset.mem_sdiff.mp (hTH hx)).1)
    rw [←matroidFinsetRank_natCast N H,hHrank,←T.finite_toSet.cast_ncard_eq] at hb
    have ht : (T:Set (Fin k ⊕ Fin ell)).ncard=3 := by simp [hTcard]
    rw [ht] at hb
    norm_num at hb
  have hmass:=matroidFlat_card_eq_loops_add_nonloop_part N H hHf
  have heDiff : matroidParallelClassOfFlat N H=H\N.loops.toFinset := by
    ext x
    simp [matroidParallelClassOfFlat]
  rw [heDiff] at hmass
  have hsum:=matroidFlat_card_eq_loops_add_parallelClasses N H hHf
  have hones : (∑ P∈matroidPointsOnLine N H,(matroidParallelClassOfFlat N P).card)=
      (matroidPointsOnLine N H).card := by
    simp only [Finset.sum_congr rfl (fun P hP=>matroidNonloopPairs_class_card_one N
      (matroidRankThreeLoopRepresentative_pairs k ell) P (matroidPointsOnLine_subset N H hP)),Finset.sum_const,
      nsmul_eq_mul,mul_one,Nat.cast_id]
  change H.card=N.loops.toFinset.card+∑ P∈matroidPointsOnLine N H,(matroidParallelClassOfFlat N P).card at hsum
  rw [hones] at hsum
  have hge:=matroidPointsOnLine_card_ge_two N H hH
  have hp : (matroidPointsOnLine N H).card=2 := by omega
  exact ⟨by change (∑ P∈matroidPointsOnLine N H,(matroidParallelClassOfFlat N P).card)=2; rw [hones,hp],hp⟩

theorem matroidRankThreeLoopRepresentative_type_counts (k ell : ℕ) :
    matroidClassTypeCount (matroidRankThreeLoopRepresentative k ell) 1=k ∧
    matroidClassTypeCount (matroidRankThreeLoopRepresentative k ell) 2=0 ∧
    matroidClassTypeCount (matroidRankThreeLoopRepresentative k ell) 3=0 := by
  let N:=matroidRankThreeLoopRepresentative k ell
  have hone P (hP : P∈matroidRankFlatFinsets N 1) : (matroidParallelClassOfFlat N P).card=1 :=
    matroidNonloopPairs_class_card_one N (matroidRankThreeLoopRepresentative_pairs k ell) P hP
  have hf : (matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=1)=
      matroidRankFlatFinsets N 1 := Finset.filter_eq_self.mpr hone
  have he (j : ℕ) (hj : j≠1) : (matroidRankFlatFinsets N 1).filter
      (fun P => (matroidParallelClassOfFlat N P).card=j)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hP,he⟩:=Finset.mem_filter.mp hP
    exact hj (he.symm.trans (hone P hP))
  have hs:=matroidParallelClassSizeParts_sum N
  change (∑ P∈matroidRankFlatFinsets N 1,(matroidParallelClassOfFlat N P).card)=_ at hs
  have hg : N.E.toFinset.card=k+ell := by simp [N]
  rw [Finset.sum_congr rfl hone,Finset.sum_const] at hs
  simp only [nsmul_eq_mul,mul_one,Nat.cast_id] at hs
  rw [hg,matroidRankThreeLoopRepresentative_loop_card] at hs
  refine ⟨?_,?_,?_⟩
  · change ((matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=1)).card=k
    rw [hf]
    omega
  · change ((matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=2)).card=0
    rw [he 2 (by decide)]
    rfl
  · change ((matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=3)).card=0
    rw [he 3 (by decide)]
    rfl

theorem matroidCorankThreeCandidate_dual (n g : ℕ) (hg : 1≤g) :
    (matroidCorankThreeCandidate n g)✶=matroidRankThreeLoopRepresentative (g+2) (n-g-2) := by
  rw [matroidCorankThreeCandidate,matroidSum_dual,
    finiteUniformMatroid_dual (g-1) Set.univ (by simp;omega),Matroid.freeOn_dual_eq]
  have he : (Set.univ:Set (Fin (g+2))).ncard-(g-1)=3 := by simp;omega
  rw [he]
  rfl

@[simp] theorem matroidCorankThreeCandidate_ground (n g : ℕ) :
    (matroidCorankThreeCandidate n g).E=Set.univ := by
  ext x
  cases x <;> simp [matroidCorankThreeCandidate,Matroid.sum_ground]

theorem matroidCorankThreeCandidate_ground_card (n g : ℕ) (hn : g+2≤n) :
    (matroidCorankThreeCandidate n g).E.toFinset.card=n := by
  rw [matroidCorankThreeCandidate_ground]
  simp only [Set.toFinset_univ,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
  omega

theorem matroidCorankThreeCandidate_dual_rank (n g : ℕ) (hg : 1≤g) :
    (matroidCorankThreeCandidate n g)✶.eRank=3 := by
  rw [matroidCorankThreeCandidate_dual n g hg]
  exact matroidRankThreeLoopRepresentative_rank _ _ (by omega)

theorem matroidCorankThreeCandidate_rank (n g : ℕ) (hg : 1≤g) (hn : g+2≤n) :
    (matroidCorankThreeCandidate n g).eRank=(n-3:ℕ) := by
  have h:=matroidRank_add_dual_rank (matroidCorankThreeCandidate n g)
  rw [matroidCorankThreeCandidate_dual_rank n g hg,matroidCorankThreeCandidate_ground_card n g hn] at h
  have hr : (matroidCorankThreeCandidate n g).eRank.toNat=n-3 := by
    simp only [ENat.toNat_ofNat] at h
    omega
  rw [←matroidRank_natCast (matroidCorankThreeCandidate n g),hr]

theorem matroidCorankThreeCandidate_girth (n g : ℕ) (hg : 1≤g) (hn : g+2≤n) :
    matroidGirth (matroidCorankThreeCandidate n g)=(g:ℕ∞) := by
  let N:=matroidRankThreeLoopRepresentative (g+2) (n-g-2)
  have hr:=matroidRankThreeLoopRepresentative_rank (g+2) (n-g-2) (by omega)
  have hs : (matroidRankFlatFinsets N 2).sup (matroidLineClassMass N)=2 := by
    have hrN : N.eRank=3 := hr
    have hne:=(matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr (by rw [hrN]; norm_num)
    rw [matroidHyperplaneFinsets_rank_three N hr] at hne
    apply le_antisymm
    · apply Finset.sup_le
      intro H hH
      exact (matroidRankThreeLoopRepresentative_line_mass _ _ (by omega) H hH).1.le
    · obtain ⟨H,hH⟩:=hne
      have he:=(matroidRankThreeLoopRepresentative_line_mass _ _ (by omega) H hH).1
      change matroidLineClassMass N H=2 at he
      have hle:=Finset.le_sup (f := matroidLineClassMass N) hH
      omega
  rw [matroidGirth_dual_rank_three _ (matroidCorankThreeCandidate_dual_rank n g hg),
    matroidCorankThreeCandidate_ground_card n g hn,matroidCorankThreeCandidate_dual n g hg,
    matroidRankThreeLoopRepresentative_loop_card,hs]
  congr 1
  omega

/-- The numerical reference is the actual sphere count of the literal
uniform/free candidate, derived from its actual rank-three dual geometry. -/
theorem matroidCorankThreeCandidate_sphere_value (n g : ℕ) (hg : 1≤g) (hn : g+2≤n) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate n g)):ℚ)=
      corankThreeCandidateValue n g := by
  let M:=matroidCorankThreeCandidate n g
  have hr:=matroidCorankThreeCandidate_dual_rank n g hg
  have hd:=matroidCorankThreeCandidate_dual n g hg
  have hcap : ∀ H∈matroidRankFlatFinsets M✶ 2,matroidLineClassMass M✶ H≤4 := by
    rw [show M✶=matroidRankThreeLoopRepresentative (g+2) (n-g-2) from hd]
    intro H hH
    have he:=(matroidRankThreeLoopRepresentative_line_mass _ _ (by omega) H hH).1
    omega
  have he:=matroidSphereCount_dual_rank_three_weighted_line_replacement M hr
  have hz : (∑ H∈matroidRankFlatFinsets M✶ 2,
      matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
        (matroidPointsOnLine M✶ H) (fun P=>(matroidParallelClassOfFlat M✶ P).card))=0 := by
    apply Finset.sum_eq_zero
    intro H hH
    apply matroidWeightedLineDelta_pair
    rw [hd] at hH ⊢
    exact (matroidRankThreeLoopRepresentative_line_mass _ _ (by omega) H hH).2
  rw [hz,add_zero,matroidPairBaseline_cap_four_profile M hr hcap] at he
  have ht:=matroidRankThreeLoopRepresentative_type_counts (g+2) (n-g-2)
  rw [hd,ht.1,ht.2.1,ht.2.2,matroidRankThreeLoopRepresentative_loop_card,
    matroidCorankThreeCandidate_ground_card n g hn] at he
  exact he

theorem matroidCorankThreeCandidate_integralH3_finrank_value (n g : ℕ)
    (hg : 1≤g) (hn : g+2≤n) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization
      (scaleTwoRipsComplex (matroidIndependenceFamily (matroidCorankThreeCandidate n g))))):ℚ)=
      corankThreeCandidateValue n g := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
    (matroidIndependenceFamily_nonempty _)]
  exact matroidCorankThreeCandidate_sphere_value n g hg hn

end
end DaisyRips
