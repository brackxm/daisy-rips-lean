/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankSix.Incidence
import DaisyRips.Matroid.CorankFive.Candidate

open Set Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

def matroidRankSixLoopRepresentative (k ell : ℕ) : Matroid (Fin k ⊕ Fin ell) :=
  (finiteUniformMatroid 6 (Set.univ:Set (Fin k))).sum (Matroid.loopyOn Set.univ)

def matroidCorankSixCandidate (n g : ℕ) : Matroid (Fin (g+5) ⊕ Fin (n-g-5)) :=
  (finiteUniformMatroid (g-1) (Set.univ:Set (Fin (g+5)))).sum (Matroid.freeOn Set.univ)

@[simp] theorem matroidRankSixLoopRepresentative_ground (k ell : ℕ) :
    (matroidRankSixLoopRepresentative k ell).E=Set.univ := by
  ext x
  cases x <;> simp [matroidRankSixLoopRepresentative,Matroid.sum_ground]

theorem matroidRankSixLoopRepresentative_rank (k ell : ℕ) (hk : 6≤k) :
    (matroidRankSixLoopRepresentative k ell).eRank=6 := by
  rw [matroidRankSixLoopRepresentative,matroidSum_loopy_eRank,
    finiteUniformMatroid_eRank 6 Set.univ (by simpa using hk)]
  norm_num

theorem matroidRankSixLoopRepresentative_nonloop_iff (k ell : ℕ) (x : Fin k ⊕ Fin ell) :
    (matroidRankSixLoopRepresentative k ell).IsNonloop x ↔ x∈Sum.inl '' Set.univ := by
  rw [←Matroid.indep_singleton]
  cases x <;> simp [matroidRankSixLoopRepresentative,Matroid.sum_indep_iff,
    finiteUniformMatroid_indep_iff,Matroid.loopyOn_indep_iff,Set.preimage]

theorem matroidRankSixLoopRepresentative_loops (k ell : ℕ) :
    (matroidRankSixLoopRepresentative k ell).loops=Sum.inr '' Set.univ := by
  ext x
  have he : x∈(matroidRankSixLoopRepresentative k ell).E := by simp
  have h:=not_congr ((Matroid.not_isLoop_iff he).trans
    (matroidRankSixLoopRepresentative_nonloop_iff k ell x))
  cases x <;> simpa [Matroid.isLoop_iff] using h

theorem matroidRankSixLoopRepresentative_loop_card (k ell : ℕ) :
    (matroidRankSixLoopRepresentative k ell).loops.toFinset.card=ell := by
  rw [←Set.ncard_eq_toFinset_card',matroidRankSixLoopRepresentative_loops,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  simp

/-- The low-rank independence predicate is derived from the literal uniform
and loopy direct-sum construction. -/
theorem matroidRankSixLoopRepresentative_indep_iff (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankSixLoopRepresentative k ell).Indep I ↔
      I⊆Sum.inl '' Set.univ ∧ I.ncard≤6 := by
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
  rw [matroidRankSixLoopRepresentative,Matroid.sum_indep_iff,finiteUniformMatroid_indep_iff,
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

theorem matroidCorankSixCandidate_dual (n g : ℕ) (hg : 1≤g) :
    (matroidCorankSixCandidate n g)✶=matroidRankSixLoopRepresentative (g+5) (n-g-5) := by
  rw [matroidCorankSixCandidate,matroidSum_dual,
    finiteUniformMatroid_dual (g-1) Set.univ (by simp;omega),Matroid.freeOn_dual_eq]
  have he : (Set.univ:Set (Fin (g+5))).ncard-(g-1)=6 := by simp;omega
  rw [he]
  rfl

@[simp] theorem matroidCorankSixCandidate_ground (n g : ℕ) :
    (matroidCorankSixCandidate n g).E=Set.univ := by
  ext x
  cases x <;> simp [matroidCorankSixCandidate,Matroid.sum_ground]

theorem matroidCorankSixCandidate_ground_card (n g : ℕ) (hn : g+5≤n) :
    (matroidCorankSixCandidate n g).E.toFinset.card=n := by
  rw [matroidCorankSixCandidate_ground]
  simp only [Set.toFinset_univ,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
  omega

theorem matroidCorankSixCandidate_dual_rank (n g : ℕ) (hg : 1≤g) :
    (matroidCorankSixCandidate n g)✶.eRank=6 := by
  rw [matroidCorankSixCandidate_dual n g hg]
  exact matroidRankSixLoopRepresentative_rank _ _ (by omega)

theorem matroidCorankSixCandidate_rank (n g : ℕ) (hg : 1≤g) (hn : g+5≤n) :
    (matroidCorankSixCandidate n g).eRank=(n-6:ℕ) := by
  have h:=matroidRank_add_dual_rank (matroidCorankSixCandidate n g)
  rw [matroidCorankSixCandidate_dual_rank n g hg,matroidCorankSixCandidate_ground_card n g hn] at h
  have hr : (matroidCorankSixCandidate n g).eRank.toNat=n-6 := by
    simp only [ENat.toNat_ofNat] at h
    omega
  rw [←matroidRank_natCast (matroidCorankSixCandidate n g),hr]

theorem matroidUniformRankSix_flat_mass {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 6 → N.Indep I)
    (F : Finset α) (r : ℕ) (hr : r ≤ 5) (hF : F ∈ matroidRankFlatFinsets N r) :
    matroidNonloopMass N F = r := by
  obtain ⟨hFf,hFr⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
  have hlo := matroidFinsetRank_le_nonloopMass N F
  rw [hFr] at hlo
  apply le_antisymm _ hlo
  by_contra! hlt
  obtain ⟨S,hSF,hSc⟩ := Finset.exists_subset_card_eq (by
    change r+1≤matroidNonloopMass N F
    omega : r+1 ≤ (F \ N.loops.toFinset).card)
  have hsub : (S:Set α) ⊆ N.E \ N.loops := by
    intro x hx
    obtain ⟨hxF,hxL⟩ := Finset.mem_sdiff.mp (hSF hx)
    exact ⟨hFf.subset_ground hxF,fun h=>hxL (Set.mem_toFinset.mpr h)⟩
  have hc : (S:Set α).ncard = r+1 := by simp [hSc]
  have hSi := hI S hsub (by omega)
  have hle := hSi.encard_le_eRk_of_subset (show (S:Set α)⊆ F from
    fun x hx=>(Finset.mem_sdiff.mp (hSF hx)).1)
  rw [←matroidFinsetRank_natCast N F,hFr,←S.finite_toSet.cast_ncard_eq,hc] at hle
  have hh : r + 1 ≤ r := by exact_mod_cast hle
  omega

theorem matroidRankSixLoopRepresentative_indep_nonloop (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankSixLoopRepresentative k ell).Indep I ↔
      I ⊆ (matroidRankSixLoopRepresentative k ell).E \ (matroidRankSixLoopRepresentative k ell).loops ∧
        I.ncard ≤ 6 := by
  rw [matroidRankSixLoopRepresentative_indep_iff]
  have h : (matroidRankSixLoopRepresentative k ell).E \ (matroidRankSixLoopRepresentative k ell).loops =
      Sum.inl '' Set.univ := by
    rw [matroidRankSixLoopRepresentative_ground, matroidRankSixLoopRepresentative_loops]
    ext x
    cases x <;> simp
  rw [h]

theorem matroidCorankSixCandidate_girth (n g : ℕ) (hg : 1≤g) (hn : g+5≤n) :
    matroidGirth (matroidCorankSixCandidate n g)=(g:ℕ∞) := by
  let N:=matroidRankSixLoopRepresentative (g+5) (n-g-5)
  have hr:=matroidRankSixLoopRepresentative_rank (g+5) (n-g-5) (by omega)
  have hs : (matroidRankFlatFinsets N 5).sup (matroidNonloopMass N)=5 := by
    have hm F (hF : F ∈ matroidRankFlatFinsets N 5) : matroidNonloopMass N F = 5 :=
      matroidUniformRankSix_flat_mass N
        (fun I hI hc => (matroidRankSixLoopRepresentative_indep_nonloop _ _ I).mpr ⟨hI,hc⟩)
        F 5 le_rfl hF
    have hrN : N.eRank=6 := hr
    have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr (by rw [hrN]; norm_num)
    rw [matroidHyperplaneFinsets_rank_six N hr] at hne
    apply le_antisymm (Finset.sup_le (fun F hF => (hm F hF).le))
    obtain ⟨F,hF⟩ := hne
    exact (hm F hF).symm.le.trans (Finset.le_sup (f:=matroidNonloopMass N) hF)
  rw [matroidGirth_dual_rank_six _ (matroidCorankSixCandidate_dual_rank n g hg),
    matroidCorankSixCandidate_ground_card n g hn,matroidCorankSixCandidate_dual n g hg,
    matroidRankSixLoopRepresentative_loop_card,hs]
  congr 1
  omega

private theorem corankSix_ground_indep_criterion {α : Type*} [Fintype α]
    (N : Matroid α) (hN : ∀ I : Set α, N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 6)
    (I : Set N.E) :
    (N.restrictSubtype N.E).Indep I ↔ (∀ x ∈ I, x.1 ∉ N.loops) ∧ I.ncard ≤ 6 := by
  rw [Matroid.restrictSubtype_indep_iff, hN, Set.ncard_image_of_injective I Subtype.val_injective]
  constructor
  · rintro ⟨hI,hc⟩
    exact ⟨fun x hx => (hI ⟨x,hx,rfl⟩).2,hc⟩
  · rintro ⟨hI,hc⟩
    refine ⟨?_,hc⟩
    rintro x ⟨y,hy,rfl⟩
    exact ⟨y.2,hI y hy⟩

/-- The actual lowest-cap dual is uniform on its actual nonloops. This
identifies its primal, on its actual ground, with the literal candidate. -/
def matroidCorankSixCapFive_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 6) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 5).sup (matroidNonloopMass M✶) = 5) :
    MatroidGroundIso M (matroidCorankSixCandidate M.E.toFinset.card g) := by
  let n := M.E.toFinset.card
  let K := matroidRankSixLoopRepresentative (g + 5) (n - g - 5)
  have hn := (matroidCorankSix_actual_cap_data M hr g hG).2
  rw [hcap] at hn
  have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hkg : K.E.ncard = (g + 5) + (n - g - 5) := by simp [K]
  have hkl : K.loops.ncard = n - g - 5 := by
    rw [Set.ncard_eq_toFinset_card']
    exact matroidRankSixLoopRepresentative_loop_card _ _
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
    rw [corankSix_ground_indep_criterion M✶ (matroidRankSix_cap_five_indep_iff M✶ hr hcap.le),
      corankSix_ground_indep_criterion K (matroidRankSixLoopRepresentative_indep_nonloop _ _),
      Set.ncard_image_of_injective I e.injective]
    dsimp only [e]
    simp only [Set.forall_mem_image, ← matroidLoopPartitionEquiv_nonloop_iff M✶ K hP hL])
  have heq : K✶ = matroidCorankSixCandidate n g := by
    dsimp only [K]
    rw [← matroidCorankSixCandidate_dual n g hg, Matroid.dual_dual]
  have ep := ed.dual
  rw [Matroid.dual_dual, heq] at ep
  exact ep

private theorem corankSix_nonloop_indep_of_groundIso {α β : Type*} [Fintype α] [Fintype β]
    {N : Matroid α} {K : Matroid β} (e : MatroidGroundIso N K)
    (hK : ∀ I : Set β, K.Indep I ↔ I ⊆ K.E \ K.loops ∧ I.ncard ≤ 6)
    (I : Set α) (hI : I ⊆ N.E \ N.loops) (hc : I.ncard ≤ 6) : N.Indep I := by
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
  rw [corankSix_ground_indep_criterion K hK]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hnx : N.IsNonloop x.1 := (Matroid.not_isLoop_iff x.2).mp (hI hx).2
    exact ((e.nonloop_iff x).mp hnx).not_isLoop
  · rwa [Set.ncard_image_of_injective J e.toEquiv.injective, ← hJc]

theorem matroidCorankSix_cap_five_iff_candidate_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 6) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) :
    (matroidRankFlatFinsets M✶ 5).sup (matroidNonloopMass M✶) = 5 ↔
      Nonempty (MatroidGroundIso M (matroidCorankSixCandidate M.E.toFinset.card g)) := by
  constructor
  · exact fun h => ⟨matroidCorankSixCapFive_groundIso M hr g hg hG h⟩
  · rintro ⟨e⟩
    have ed := e.dual
    rw [matroidCorankSixCandidate_dual _ g hg] at ed
    refine le_antisymm (Finset.sup_le ?_) (matroidCorankSix_actual_cap_data M hr g hG).1
    intro F hF
    exact (matroidUniformRankSix_flat_mass M✶
      (corankSix_nonloop_indep_of_groundIso ed (matroidRankSixLoopRepresentative_indep_nonloop _ _))
      F 5 le_rfl hF).le


/-- All low-rank flats of a uniform nonloop support are counted exactly
by its subsets of the indicated cardinality, including inside a flat. -/
theorem matroidUniformRankSix_flatsBelow_card {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 6 → N.Indep I)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) (r : ℕ) (hr : r≤5) :
    (matroidFlatsBelow N r F).card = (matroidNonloopMass N F).choose r := by
  let f := fun G : Finset α => G \ N.loops.toFinset
  have hset : (matroidFlatsBelow N r F).image f =
      (F \ N.loops.toFinset).powersetCard r := by
    ext S
    simp only [Finset.mem_image,mem_powersetCard]
    constructor
    · rintro ⟨G,hG,rfl⟩
      obtain ⟨hGr,hGF⟩ := Finset.mem_filter.mp hG
      refine ⟨Finset.sdiff_subset_sdiff_left _ hGF, ?_⟩
      exact matroidUniformRankSix_flat_mass N hI G r hr hGr
    · rintro ⟨hSF,hSc⟩
      have hs : (S:Set α)⊆N.E \ N.loops := by
        intro x hx
        obtain ⟨hxF,hxL⟩ := Finset.mem_sdiff.mp (hSF hx)
        exact ⟨hF.subset_ground hxF,fun hl => hxL (Set.mem_toFinset.mpr hl)⟩
      have hSn : (S:Set α).ncard = r := by rw [Set.ncard_eq_toFinset_card',Finset.toFinset_coe,hSc]
      have hSi := hI S hs (by omega)
      let G := matroidClosureFinset N S
      have hGf : N.IsFlat (G:Set α) := matroidClosureFinset_isFlat N S
      have hGr : G ∈ matroidRankFlatFinsets N r :=
        (mem_matroidRankFlatFinsets N r G).mpr ⟨hGf,by
          rw [show G = matroidClosureFinset N S by rfl,matroidClosureFinset_rank,
            ((matroidFinsetRank_eq_card_iff N S).mpr hSi),hSc]⟩
      refine ⟨G,Finset.mem_filter.mpr ⟨hGr,matroidClosureFinset_subset_flat N S F hF
        (Finset.Subset.trans hSF Finset.sdiff_subset)⟩,?_⟩
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨matroidSubset_closureFinset N S
          (fun y hy=>Set.mem_toFinset.mpr (hs hy).1) hx,
          fun hL => (hs hx).2 (Set.mem_toFinset.mp hL)⟩
      · rw [show (f G).card = matroidNonloopMass N G by rfl,
          matroidUniformRankSix_flat_mass N hI G r hr hGr,hSc]
  have hinj : Set.InjOn f (↑(matroidFlatsBelow N r F):Set (Finset α)) := by
    intro X hX Y hY hxy
    have hx := matroidFlat_loopsFinset_subset N X
      ((mem_matroidRankFlatFinsets N r X).mp (Finset.mem_filter.mp hX).1).1
    have hy := matroidFlat_loopsFinset_subset N Y
      ((mem_matroidRankFlatFinsets N r Y).mp (Finset.mem_filter.mp hY).1).1
    change X \ N.loops.toFinset = Y \ N.loops.toFinset at hxy
    have he := congrArg (fun U : Finset α => U ∪ N.loops.toFinset) hxy
    rwa [Finset.sdiff_union_of_subset hx,Finset.sdiff_union_of_subset hy] at he
  have hcard := Finset.card_image_of_injOn hinj
  rw [hset,Finset.card_powersetCard] at hcard
  exact hcard.symm

theorem matroidUniformRankSix_rankFlats_card {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 6 → N.Indep I)
    (r : ℕ) (hr : r≤5) :
    (matroidRankFlatFinsets N r).card = (matroidNonloopMass N N.E.toFinset).choose r := by
  simpa only [matroidFlatsBelow_ground] using
    matroidUniformRankSix_flatsBelow_card N hI N.E.toFinset (matroidGround_isFlat_finset N) r hr

theorem matroidUniformRankSix_rankFiveValue {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 6 → N.Indep I)
    (v : ℕ → ℚ) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 5) :
    matroidRankFiveValue N v F = v 5 - 5*v 4 + 10*v 3 - 10*v 2 + 5*v 1 := by
  have hI5 (I : Set α) (hsub : I ⊆ N.E \ N.loops) (hc : I.ncard ≤ 5) := hI I hsub (by omega)
  have hFf := ((mem_matroidRankFlatFinsets N 5 F).mp hF).1
  have hsum1 : (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneValue N v P) =
      ∑ _ ∈ matroidFlatsBelow N 1 F, v 1 := by
    apply Finset.sum_congr rfl
    intro P hp
    rw [matroidRankOneValue,
      matroidUniformRankSix_flat_mass N hI P 1 (by decide) (Finset.mem_filter.mp hp).1]
  have hsum2 : (∑ L ∈ matroidFlatsBelow N 2 F, matroidRankTwoValue N v L) =
      ∑ _ ∈ matroidFlatsBelow N 2 F, (v 2-2*v 1) := by
    apply Finset.sum_congr rfl
    intro L hl
    exact matroidUniformRankFive_rankTwoValue N hI5 v L (Finset.mem_filter.mp hl).1
  have hsum3 : (∑ P ∈ matroidFlatsBelow N 3 F, matroidRankThreeValue N v P) =
      ∑ _ ∈ matroidFlatsBelow N 3 F, (v 3-3*v 2+3*v 1) := by
    apply Finset.sum_congr rfl
    intro P hp
    exact matroidUniformRankFive_rankThreeValue N hI5 v P (Finset.mem_filter.mp hp).1
  have hsum4 : (∑ P ∈ matroidFlatsBelow N 4 F, matroidRankFourValue N v P) =
      ∑ _ ∈ matroidFlatsBelow N 4 F, (v 4-4*v 3+6*v 2-4*v 1) := by
    apply Finset.sum_congr rfl
    intro P hp
    exact matroidUniformRankFive_rankFourValue N hI5 v P (Finset.mem_filter.mp hp).1
  unfold matroidRankFiveValue
  rw [hsum1,hsum2,hsum3,hsum4,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,
    matroidUniformRankSix_flatsBelow_card N hI F hFf 1 (by decide),
    matroidUniformRankSix_flatsBelow_card N hI F hFf 2 (by decide),
    matroidUniformRankSix_flatsBelow_card N hI F hFf 3 (by decide),
    matroidUniformRankSix_flatsBelow_card N hI F hFf 4 (by decide),
    matroidUniformRankSix_flat_mass N hI F 5 le_rfl hF]
  norm_num [Nat.choose]
  ring

def corankSixUniformSphereValue (n ell : ℕ) : ℚ :=
  let m := n-ell
  let v := fun t => matroidFlatContribution n (ell+t)-matroidFlatContribution n ell
  matroidBooleanBeta n - matroidFlatContribution n ell -
    ((m:ℚ)*v 1 + (m.choose 2:ℚ)*(v 2-2*v 1) +
      (m.choose 3:ℚ)*(v 3-3*v 2+3*v 1) +
      (m.choose 4:ℚ)*(v 4-4*v 3+6*v 2-4*v 1) +
      (m.choose 5:ℚ)*(v 5-5*v 4+10*v 3-10*v 2+5*v 1)) +
    (2:ℚ)^ell*(m.choose 5:ℚ)*((m-6).choose 3:ℚ)

/-- Exact candidate-core value from actual rank-six flat counts. -/
theorem matroidSphereCount_uniform_rank_six_dual {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=6)
    (hI : ∀ I : Set α, I ⊆ M✶.E \ M✶.loops → I.ncard ≤ 6 → M✶.Indep I) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      corankSixUniformSphereValue M.E.toFinset.card M✶.loops.toFinset.card := by
  rw [matroidSphereCount_dual_rank_six_incidence M hr]
  dsimp only
  let N := M✶
  let n := M.E.toFinset.card
  let l := N.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  have hmass : matroidNonloopMass N N.E.toFinset = n-l := by
    have h := matroidFlat_card_eq_loopMass N N.E.toFinset (matroidGround_isFlat_finset N)
    have hn : N.E.toFinset.card = n := congrArg Finset.card (Set.toFinset_congr M.dual_ground)
    change N.E.toFinset.card = l + matroidNonloopMass N N.E.toFinset at h
    omega
  have hc (r : ℕ) (hh : r≤5) : (matroidRankFlatFinsets N r).card = (n-l).choose r := by
    rw [matroidUniformRankSix_rankFlats_card N hI r hh,hmass]
  have hsum1 : (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N v P) =
      ∑ _ ∈ matroidRankFlatFinsets N 1, v 1 := by
    apply Finset.sum_congr rfl
    intro P hp
    rw [matroidRankOneValue,matroidUniformRankSix_flat_mass N hI P 1 (by decide) hp]
  have hI5 (I : Set α) (hsub : I ⊆ N.E \ N.loops) (hc : I.ncard ≤ 5) := hI I hsub (by omega)
  have hsum2 : (∑ L ∈ matroidRankFlatFinsets N 2, matroidRankTwoValue N v L) =
      ∑ _ ∈ matroidRankFlatFinsets N 2, (v 2-2*v 1) := by
    apply Finset.sum_congr rfl
    intro L hl
    exact matroidUniformRankFive_rankTwoValue N hI5 v L hl
  have hsum3 : (∑ F ∈ matroidRankFlatFinsets N 3, matroidRankThreeValue N v F) =
      ∑ _ ∈ matroidRankFlatFinsets N 3, (v 3-3*v 2+3*v 1) := by
    apply Finset.sum_congr rfl
    intro F hf
    exact matroidUniformRankFive_rankThreeValue N hI5 v F hf
  have hsum4 : (∑ F ∈ matroidRankFlatFinsets N 4, matroidRankFourValue N v F) =
      ∑ _ ∈ matroidRankFlatFinsets N 4, (v 4-4*v 3+6*v 2-4*v 1) := by
    apply Finset.sum_congr rfl
    intro F hf
    exact matroidUniformRankFive_rankFourValue N hI5 v F hf
  have hsum5 : (∑ F ∈ matroidRankFlatFinsets N 5, matroidRankFiveValue N v F) =
      ∑ _ ∈ matroidRankFlatFinsets N 5, (v 5-5*v 4+10*v 3-10*v 2+5*v 1) := by
    apply Finset.sum_congr rfl
    intro F hf
    exact matroidUniformRankSix_rankFiveValue N hI v F hf
  have hcorr : (∑ F ∈ matroidRankFlatFinsets N 5,
      (((n-F.card-1).choose 3:ℕ):ℚ)*matroidRankFiveSigma N F) =
      ∑ _ ∈ matroidRankFlatFinsets N 5, (((n-l-6).choose 3:ℕ):ℚ) := by
    apply Finset.sum_congr rfl
    intro F hf
    have hm := matroidUniformRankSix_flat_mass N hI F 5 le_rfl hf
    have hFcard := matroidFlat_card_eq_loopMass N F ((mem_matroidRankFlatFinsets N 5 F).mp hf).1
    rw [hm] at hFcard
    unfold matroidRankFiveSigma
    rw [matroidUniformRankSix_rankFiveValue N hI _ F hf]
    have hc : n-F.card-1=n-l-6 := by omega
    rw [hc]
    norm_num [matroidNonemptyChoice]
  change matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankFiveValue N v +
      (2:ℚ)^l * (∑ F ∈ matroidRankFlatFinsets N 5,
        (((n-F.card-1).choose 3 : ℕ):ℚ)*matroidRankFiveSigma N F) = corankSixUniformSphereValue n l
  unfold matroidThroughRankFiveValue matroidThroughRankFourValue matroidThroughRankThreeValue matroidThroughRankTwoValue
  rw [hsum1,hsum2,hsum3,hsum4,hsum5,hcorr]
  simp only [Finset.sum_const,nsmul_eq_mul,hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),
    hc 4 (by decide),hc 5 le_rfl,Nat.choose_one_right]
  unfold corankSixUniformSphereValue
  dsimp only [v]
  ring

theorem matroidCorankSixCandidate_sphere_value (n g : ℕ) (hg : 1≤g) (hn : g+5≤n) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankSixCandidate n g)) : ℚ) =
      corankSixUniformSphereValue n (n-g-5) := by
  rw [matroidSphereCount_uniform_rank_six_dual _ (matroidCorankSixCandidate_dual_rank n g hg)]
  · rw [matroidCorankSixCandidate_ground_card n g hn,matroidCorankSixCandidate_dual n g hg,
      matroidRankSixLoopRepresentative_loop_card]
  · rw [matroidCorankSixCandidate_dual n g hg]
    intro I hI hc
    exact (matroidRankSixLoopRepresentative_indep_nonloop _ _ I).mpr ⟨hI,hc⟩

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_six_candidate_value (n g : ℕ)
    (hg : 1≤g) (hn : g+5≤n) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankSixCandidate n g))))) : ℚ) =
      corankSixUniformSphereValue n (n-g-5) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
    (matroidIndependenceFamily_nonempty _)]
  exact matroidCorankSixCandidate_sphere_value n g hg hn

/-- The minimal actual rank-four hyperplane cap realizes exactly the
literal uniform/free candidate on the actual ground. -/
theorem matroidSphereCount_corank_six_cap_five_eq_candidate {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=6) (g : ℕ) (hg : 1≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 5).sup (matroidNonloopMass M✶)=5) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankSixCandidate M.E.toFinset.card g)) : ℚ) := by
  have h := (matroidCorankSix_actual_cap_data M hr g hG).2
  rw [hcap] at h
  rw [matroidSphereCount_uniform_rank_six_dual M hr
    (fun I hi hc => (matroidRankSix_cap_five_indep_iff M✶ hr hcap.le I).mpr ⟨hi,hc⟩),
    matroidCorankSixCandidate_sphere_value _ g hg (by omega)]
  congr 1
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_six_cap_five_eq_candidate
    {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=6) (g : ℕ) (hg : 1≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 5).sup (matroidNonloopMass M✶)=5) :
    let Mstar := matroidCorankSixCandidate M.E.toFinset.card g
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar)))) : ℚ) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_six_cap_five_eq_candidate M hr g hg hG hcap

end
end DaisyRips
