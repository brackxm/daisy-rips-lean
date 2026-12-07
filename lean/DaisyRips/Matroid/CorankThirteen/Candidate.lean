/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.RankIncidenceLoss
import DaisyRips.Matroid.CorankThree.EqualityIso
import DaisyRips.Matroid.RankRemainder

open Set Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

abbrev matroidCorankThirteenCap {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  matroidHyperplaneCap M✶

theorem matroidCorankThirteen_actual_cap_data {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 13) (g : ℕ) (hG : matroidGirth M = (g:ℕ∞)) :
    12 ≤ matroidCorankThirteenCap M ∧
      M.E.toFinset.card = M✶.loops.toFinset.card + g + matroidCorankThirteenCap M :=
  matroidDualCap_data M 12 g (by simp [hr]) hG

theorem matroidRankThirteen_cap_twelve_indep_iff {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 13) (hcap : matroidHyperplaneCap N ≤ 12) (I : Set α) :
    N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 13 :=
  matroidIndep_iff_nonloop_of_cap_le N 12 (by simp [hr]) hcap I

def matroidRankThirteenLoopRepresentative (k ell : ℕ) : Matroid (Fin k ⊕ Fin ell) :=
  (finiteUniformMatroid 13 (Set.univ:Set (Fin k))).sum (Matroid.loopyOn Set.univ)

def matroidCorankThirteenCandidate (n g : ℕ) : Matroid (Fin (g+12) ⊕ Fin (n-g-12)) :=
  (finiteUniformMatroid (g-1) (Set.univ:Set (Fin (g+12)))).sum (Matroid.freeOn Set.univ)

@[simp] theorem matroidRankThirteenLoopRepresentative_ground (k ell : ℕ) :
    (matroidRankThirteenLoopRepresentative k ell).E=Set.univ := by
  ext x
  cases x <;> simp [matroidRankThirteenLoopRepresentative,Matroid.sum_ground]

theorem matroidRankThirteenLoopRepresentative_rank (k ell : ℕ) (hk : 13≤k) :
    (matroidRankThirteenLoopRepresentative k ell).eRank=13 := by
  rw [matroidRankThirteenLoopRepresentative,matroidSum_loopy_eRank,
    finiteUniformMatroid_eRank 13 Set.univ (by simpa using hk)]
  norm_num

theorem matroidRankThirteenLoopRepresentative_nonloop_iff (k ell : ℕ) (x : Fin k ⊕ Fin ell) :
    (matroidRankThirteenLoopRepresentative k ell).IsNonloop x ↔ x∈Sum.inl '' Set.univ := by
  rw [←Matroid.indep_singleton]
  cases x <;> simp [matroidRankThirteenLoopRepresentative,Matroid.sum_indep_iff,
    finiteUniformMatroid_indep_iff,Matroid.loopyOn_indep_iff,Set.preimage]

theorem matroidRankThirteenLoopRepresentative_loops (k ell : ℕ) :
    (matroidRankThirteenLoopRepresentative k ell).loops=Sum.inr '' Set.univ := by
  ext x
  have he : x∈(matroidRankThirteenLoopRepresentative k ell).E := by simp
  have h:=not_congr ((Matroid.not_isLoop_iff he).trans
    (matroidRankThirteenLoopRepresentative_nonloop_iff k ell x))
  cases x <;> simpa [Matroid.isLoop_iff] using h

theorem matroidRankThirteenLoopRepresentative_loop_card (k ell : ℕ) :
    (matroidRankThirteenLoopRepresentative k ell).loops.toFinset.card=ell := by
  rw [←Set.ncard_eq_toFinset_card',matroidRankThirteenLoopRepresentative_loops,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  simp

/-- The low-rank independence predicate is derived from the literal uniform
and loopy direct-sum construction. -/
theorem matroidRankThirteenLoopRepresentative_indep_iff (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankThirteenLoopRepresentative k ell).Indep I ↔
      I⊆Sum.inl '' Set.univ ∧ I.ncard≤13 := by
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
  rw [matroidRankThirteenLoopRepresentative,Matroid.sum_indep_iff,finiteUniformMatroid_indep_iff,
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

theorem matroidCorankThirteenCandidate_dual (n g : ℕ) (hg : 1≤g) :
    (matroidCorankThirteenCandidate n g)✶=matroidRankThirteenLoopRepresentative (g+12) (n-g-12) := by
  rw [matroidCorankThirteenCandidate,matroidSum_dual,
    finiteUniformMatroid_dual (g-1) Set.univ (by simp;omega),Matroid.freeOn_dual_eq]
  have he : (Set.univ:Set (Fin (g+12))).ncard-(g-1)=13 := by simp;omega
  rw [he]
  rfl

@[simp] theorem matroidCorankThirteenCandidate_ground (n g : ℕ) :
    (matroidCorankThirteenCandidate n g).E=Set.univ := by
  ext x
  cases x <;> simp [matroidCorankThirteenCandidate,Matroid.sum_ground]

theorem matroidCorankThirteenCandidate_ground_card (n g : ℕ) (hn : g+12≤n) :
    (matroidCorankThirteenCandidate n g).E.toFinset.card=n := by
  rw [matroidCorankThirteenCandidate_ground]
  simp only [Set.toFinset_univ,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
  omega

theorem matroidCorankThirteenCandidate_dual_rank (n g : ℕ) (hg : 1≤g) :
    (matroidCorankThirteenCandidate n g)✶.eRank=13 := by
  rw [matroidCorankThirteenCandidate_dual n g hg]
  exact matroidRankThirteenLoopRepresentative_rank _ _ (by omega)

theorem matroidCorankThirteenCandidate_rank (n g : ℕ) (hg : 1≤g) (hn : g+12≤n) :
    (matroidCorankThirteenCandidate n g).eRank=(n-13:ℕ) := by
  have h:=matroidRank_add_dual_rank (matroidCorankThirteenCandidate n g)
  rw [matroidCorankThirteenCandidate_dual_rank n g hg,matroidCorankThirteenCandidate_ground_card n g hn] at h
  have hr : (matroidCorankThirteenCandidate n g).eRank.toNat=n-13 := by
    simp only [ENat.toNat_ofNat] at h
    omega
  rw [←matroidRank_natCast (matroidCorankThirteenCandidate n g),hr]

theorem matroidUniformRankThirteen_flat_mass {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 13 → N.Indep I)
    (F : Finset α) (r : ℕ) (hr : r ≤ 12) (hF : F ∈ matroidRankFlatFinsets N r) :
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

theorem matroidRankThirteenLoopRepresentative_indep_nonloop (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankThirteenLoopRepresentative k ell).Indep I ↔
      I ⊆ (matroidRankThirteenLoopRepresentative k ell).E \ (matroidRankThirteenLoopRepresentative k ell).loops ∧
        I.ncard ≤ 13 := by
  rw [matroidRankThirteenLoopRepresentative_indep_iff]
  have h : (matroidRankThirteenLoopRepresentative k ell).E \ (matroidRankThirteenLoopRepresentative k ell).loops =
      Sum.inl '' Set.univ := by
    rw [matroidRankThirteenLoopRepresentative_ground, matroidRankThirteenLoopRepresentative_loops]
    ext x
    cases x <;> simp
  rw [h]

theorem matroidCorankThirteenCandidate_girth (n g : ℕ) (hg : 1≤g) (hn : g+12≤n) :
    matroidGirth (matroidCorankThirteenCandidate n g)=(g:ℕ∞) := by
  let N:=matroidRankThirteenLoopRepresentative (g+12) (n-g-12)
  have hr:=matroidRankThirteenLoopRepresentative_rank (g+12) (n-g-12) (by omega)
  have hs : (matroidRankFlatFinsets N 12).sup (matroidNonloopMass N)=12 := by
    have hm F (hF : F ∈ matroidRankFlatFinsets N 12) : matroidNonloopMass N F = 12 :=
      matroidUniformRankThirteen_flat_mass N
        (fun I hI hc => (matroidRankThirteenLoopRepresentative_indep_nonloop _ _ I).mpr ⟨hI,hc⟩)
        F 12 le_rfl hF
    have hrN : N.eRank=13 := hr
    have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr (by rw [hrN]; norm_num)
    rw [matroidHyperplaneFinsets_eq_rankFlats N 12 (by simp [hrN])] at hne
    apply le_antisymm (Finset.sup_le (fun F hF => (hm F hF).le))
    obtain ⟨F,hF⟩ := hne
    exact (hm F hF).symm.le.trans (Finset.le_sup (f:=matroidNonloopMass N) hF)
  have hp : 0 < (matroidCorankThirteenCandidate n g)✶.eRank.toNat := by
    simp [matroidCorankThirteenCandidate_dual_rank n g hg]
  have hN : N.eRank.toNat = 12+1 := by
    change (matroidRankThirteenLoopRepresentative (g+12) (n-g-12)).eRank.toNat = _
    simp [hr]
  rw [matroidGirth_eq_nonloopMass_sub_cap _ hp, matroidCorankThirteenCandidate_ground_card n g hn,
    matroidCorankThirteenCandidate_dual n g hg, matroidRankThirteenLoopRepresentative_loop_card]
  change (((n-(n-g-12)-matroidHyperplaneCap N:ℕ):ℕ∞)) = _
  rw [matroidHyperplaneCap, matroidHyperplaneFinsets_eq_rankFlats N 12 hN, hs]
  congr 1
  omega

private theorem corankThirteen_ground_indep_criterion {α : Type*} [Fintype α]
    (N : Matroid α) (hN : ∀ I : Set α, N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 13)
    (I : Set N.E) :
    (N.restrictSubtype N.E).Indep I ↔ (∀ x ∈ I, x.1 ∉ N.loops) ∧ I.ncard ≤ 13 := by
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
def matroidCorankThirteenCapTwelve_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 13) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hcap : matroidCorankThirteenCap M = 12) :
    MatroidGroundIso M (matroidCorankThirteenCandidate M.E.toFinset.card g) := by
  let n := M.E.toFinset.card
  let K := matroidRankThirteenLoopRepresentative (g + 12) (n - g - 12)
  have hn := (matroidCorankThirteen_actual_cap_data M hr g hG).2
  rw [hcap] at hn
  have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hkg : K.E.ncard = (g + 12) + (n - g - 12) := by simp [K]
  have hkl : K.loops.ncard = n - g - 12 := by
    rw [Set.ncard_eq_toFinset_card']
    exact matroidRankThirteenLoopRepresentative_loop_card _ _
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
    rw [corankThirteen_ground_indep_criterion M✶ (matroidRankThirteen_cap_twelve_indep_iff M✶ hr hcap.le),
      corankThirteen_ground_indep_criterion K (matroidRankThirteenLoopRepresentative_indep_nonloop _ _),
      Set.ncard_image_of_injective I e.injective]
    dsimp only [e]
    simp only [Set.forall_mem_image, ← matroidLoopPartitionEquiv_nonloop_iff M✶ K hP hL])
  have heq : K✶ = matroidCorankThirteenCandidate n g := by
    dsimp only [K]
    rw [← matroidCorankThirteenCandidate_dual n g hg, Matroid.dual_dual]
  have ep := ed.dual
  rw [Matroid.dual_dual, heq] at ep
  exact ep

private theorem corankThirteen_nonloop_indep_of_groundIso {α β : Type*} [Fintype α] [Fintype β]
    {N : Matroid α} {K : Matroid β} (e : MatroidGroundIso N K)
    (hK : ∀ I : Set β, K.Indep I ↔ I ⊆ K.E \ K.loops ∧ I.ncard ≤ 13)
    (I : Set α) (hI : I ⊆ N.E \ N.loops) (hc : I.ncard ≤ 13) : N.Indep I := by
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
  rw [corankThirteen_ground_indep_criterion K hK]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hnx : N.IsNonloop x.1 := (Matroid.not_isLoop_iff x.2).mp (hI hx).2
    exact ((e.nonloop_iff x).mp hnx).not_isLoop
  · rwa [Set.ncard_image_of_injective J e.toEquiv.injective, ← hJc]

theorem matroidCorankThirteen_cap_twelve_iff_candidate_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 13) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) :
    matroidCorankThirteenCap M = 12 ↔
      Nonempty (MatroidGroundIso M (matroidCorankThirteenCandidate M.E.toFinset.card g)) := by
  constructor
  · exact fun h => ⟨matroidCorankThirteenCapTwelve_groundIso M hr g hg hG h⟩
  · rintro ⟨e⟩
    have ed := e.dual
    rw [matroidCorankThirteenCandidate_dual _ g hg] at ed
    refine le_antisymm ?_ (matroidCorankThirteen_actual_cap_data M hr g hG).1
    change matroidHyperplaneCap M✶ ≤ 12
    rw [matroidHyperplaneCap, matroidHyperplaneFinsets_eq_rankFlats M✶ 12 (by simp [hr])]
    apply Finset.sup_le
    intro F hF
    exact (matroidUniformRankThirteen_flat_mass M✶
      (corankThirteen_nonloop_indep_of_groundIso ed (matroidRankThirteenLoopRepresentative_indep_nonloop _ _))
      F 12 le_rfl hF).le


/-- All low-rank flats of a uniform nonloop support are counted exactly
by its subsets of the indicated cardinality, including inside a flat. -/
theorem matroidUniformRankThirteen_flatsBelow_card {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 13 → N.Indep I)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) (r : ℕ) (hr : r≤12) :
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
      exact matroidUniformRankThirteen_flat_mass N hI G r hr hGr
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
          matroidUniformRankThirteen_flat_mass N hI G r hr hGr,hSc]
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

theorem matroidUniformRankThirteen_rankFlats_card {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 13 → N.Indep I)
    (r : ℕ) (hr : r≤12) :
    (matroidRankFlatFinsets N r).card = (matroidNonloopMass N N.E.toFinset).choose r := by
  simpa only [matroidFlatsBelow_ground] using
    matroidUniformRankThirteen_flatsBelow_card N hI N.E.toFinset (matroidGround_isFlat_finset N) r hr

/-- A flat with nonloop mass equal to its rank has a unique spanning
nonloop subset, namely its entire nonloop part. -/
private theorem rankThirteen_supportTransform_of_mass_eq_rank {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F : Set α))
    (r : ℕ) (hr : matroidFinsetRank N F = r) (hm : matroidNonloopMass N F = r) :
    matroidSupportTransform N F = (Polynomial.X-1)^r := by
  let S := F \ N.loops.toFinset
  have hS : S.card = r := hm
  have hcl : matroidClosureFinset N S = F := by
    apply Finset.coe_injective
    change ((N.closure (S : Set α)).toFinset : Set α) = (F : Set α)
    rw [Set.coe_toFinset]
    change N.closure ((F \ N.loops.toFinset : Finset α) : Set α) = F
    rw [Finset.coe_sdiff, Set.coe_toFinset, Matroid.closure_sdiff_loops_eq, hF.closure]
  have hfilter : S.powerset.filter (fun T => matroidClosureFinset N T = F) = {S} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hTS, ht⟩
      apply Finset.eq_of_subset_of_card_le hTS
      have h := matroidFinsetRank_le_card N T
      rw [← matroidClosureFinset_rank, ht, hr, ← hS] at h
      exact h
    · rintro rfl
      exact ⟨Finset.Subset.rfl, hcl⟩
  unfold matroidSupportTransform
  change ∑ T ∈ S.powerset.filter (fun T => matroidClosureFinset N T = F),
    (Polynomial.X-1)^T.card = _
  rw [hfilter, Finset.sum_singleton, hS]


def corankThirteenUniformSphereValue (n ell : ℕ) : ℚ :=
  let m := n-ell
  let v := fun t => matroidFlatContribution n (ell+t)-matroidFlatContribution n ell
  matroidBooleanBeta n - matroidFlatContribution n ell -
    (∑ j ∈ Finset.range 13, (m.choose j:ℚ)*matroidGridDelta v j 0) +
    (2:ℚ)^ell*(m.choose 12:ℚ)*((m-13).choose 3:ℚ)

/-- At a uniform rank-thirteen dual, each rank layer contributes a
binomial multiplicity times a unit difference of the mass potential. -/
theorem matroidSphereCount_uniform_rank_thirteen_dual {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=13)
    (hI : ∀ I : Set α, I ⊆ M✶.E \ M✶.loops → I.ncard ≤ 13 → M✶.Indep I) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      corankThirteenUniformSphereValue M.E.toFinset.card M✶.loops.toFinset.card := by
  rw [matroidSphereCount_rankIncidence M 12 (by simp [hr]) (by decide)]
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
  have hc (r : ℕ) (hh : r≤12) : (matroidRankFlatFinsets N r).card = (n-l).choose r := by
    rw [matroidUniformRankThirteen_rankFlats_card N hI r hh, hmass]
  have hdelta (r : ℕ) (hh : r≤12) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N r)
      (w : ℕ → ℚ) : matroidFlatIncidenceValue N w F = matroidGridDelta w r 0 := by
    obtain ⟨hflat,hRank⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
    rw [matroidFlatIncidenceValue, rankThirteen_supportTransform_of_mass_eq_rank N F hflat r hRank
      (matroidUniformRankThirteen_flat_mass N hI F r hh hF)]
    simpa only [pow_zero, one_mul] using matroidRemainderLinear_delta w r 0
  have hsum : matroidRankIncidenceSum N v 13 =
      ∑ j ∈ Finset.range 13, ((n-l).choose j:ℚ)*matroidGridDelta v j 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j≤12 := by have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_congr rfl (fun F hF => hdelta j hj' F hF v),
      Finset.sum_const,nsmul_eq_mul,hc j hj']
  have hcorr : (∑ F ∈ matroidRankFlatFinsets N 12,
      ((n-F.card-1).choose 3:ℚ)*matroidFlatIncidenceValue N matroidNonemptyChoice F) =
      ((n-l).choose 12:ℚ)*((n-l-13).choose 3:ℚ) := by
    rw [← hc 12 le_rfl, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro F hF
    have hcard := matroidFlat_card_eq_loopMass N F ((mem_matroidRankFlatFinsets N 12 F).mp hF).1
    rw [matroidUniformRankThirteen_flat_mass N hI F 12 le_rfl hF] at hcard
    rw [hdelta 12 le_rfl F hF]
    have he : matroidGridDelta matroidNonemptyChoice 12 0 = 1 := by
      norm_num [matroidGridDelta,matroidNonemptyChoice]
    rw [he,mul_one,show n-F.card-1=n-l-13 by omega]
  change matroidBooleanBeta n - matroidFlatContribution n l - matroidRankIncidenceSum N v 13 +
    (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets N 12,
      ((n-F.card-1).choose 3:ℚ)*matroidFlatIncidenceValue N matroidNonemptyChoice F) = _
  rw [hsum, hcorr]
  unfold corankThirteenUniformSphereValue
  change _ = matroidBooleanBeta n - matroidFlatContribution n l -
    (∑ j ∈ Finset.range 13, ((n-l).choose j:ℚ)*matroidGridDelta v j 0) +
    (2:ℚ)^l*((n-l).choose 12:ℚ)*((n-l-13).choose 3:ℚ)
  ring

theorem matroidCorankThirteenCandidate_sphere_value (n g : ℕ) (hg : 1≤g) (hn : g+12≤n) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThirteenCandidate n g)) : ℚ) =
      corankThirteenUniformSphereValue n (n-g-12) := by
  rw [matroidSphereCount_uniform_rank_thirteen_dual _ (matroidCorankThirteenCandidate_dual_rank n g hg)]
  · rw [matroidCorankThirteenCandidate_ground_card n g hn,matroidCorankThirteenCandidate_dual n g hg,
      matroidRankThirteenLoopRepresentative_loop_card]
  · rw [matroidCorankThirteenCandidate_dual n g hg]
    intro I hI hc
    exact (matroidRankThirteenLoopRepresentative_indep_nonloop _ _ I).mpr ⟨hI,hc⟩

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_candidate_value (n g : ℕ)
    (hg : 1≤g) (hn : g+12≤n) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankThirteenCandidate n g))))) : ℚ) =
      corankThirteenUniformSphereValue n (n-g-12) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
    (matroidIndependenceFamily_nonempty _)]
  exact matroidCorankThirteenCandidate_sphere_value n g hg hn

/-- The minimal actual rank-twelve hyperplane cap realizes exactly the
literal uniform/free candidate on the actual ground. -/
theorem matroidSphereCount_corank_thirteen_cap_twelve_eq_candidate {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=13) (g : ℕ) (hg : 1≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : matroidCorankThirteenCap M=12) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThirteenCandidate M.E.toFinset.card g)) : ℚ) := by
  have h := (matroidCorankThirteen_actual_cap_data M hr g hG).2
  rw [hcap] at h
  rw [matroidSphereCount_uniform_rank_thirteen_dual M hr
    (fun I hi hc => (matroidRankThirteen_cap_twelve_indep_iff M✶ hr hcap.le I).mpr ⟨hi,hc⟩),
    matroidCorankThirteenCandidate_sphere_value _ g hg (by omega)]
  congr 1
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_thirteen_cap_twelve_eq_candidate
    {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=13) (g : ℕ) (hg : 1≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : matroidCorankThirteenCap M=12) :
    let Mstar := matroidCorankThirteenCandidate M.E.toFinset.card g
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar)))) : ℚ) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_thirteen_cap_twelve_eq_candidate M hr g hg hG hcap

end
end DaisyRips
