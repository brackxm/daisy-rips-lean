/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankTen.Loss
import DaisyRips.Matroid.CorankNine.Candidate

open Set Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

def matroidRankTenLoopRepresentative (k ell : ℕ) : Matroid (Fin k ⊕ Fin ell) :=
  (finiteUniformMatroid 10 (Set.univ:Set (Fin k))).sum (Matroid.loopyOn Set.univ)

def matroidCorankTenCandidate (n g : ℕ) : Matroid (Fin (g+9) ⊕ Fin (n-g-9)) :=
  (finiteUniformMatroid (g-1) (Set.univ:Set (Fin (g+9)))).sum (Matroid.freeOn Set.univ)

@[simp] theorem matroidRankTenLoopRepresentative_ground (k ell : ℕ) :
    (matroidRankTenLoopRepresentative k ell).E=Set.univ := by
  ext x
  cases x <;> simp [matroidRankTenLoopRepresentative,Matroid.sum_ground]

theorem matroidRankTenLoopRepresentative_rank (k ell : ℕ) (hk : 10≤k) :
    (matroidRankTenLoopRepresentative k ell).eRank=10 := by
  rw [matroidRankTenLoopRepresentative,matroidSum_loopy_eRank,
    finiteUniformMatroid_eRank 10 Set.univ (by simpa using hk)]
  norm_num

theorem matroidRankTenLoopRepresentative_nonloop_iff (k ell : ℕ) (x : Fin k ⊕ Fin ell) :
    (matroidRankTenLoopRepresentative k ell).IsNonloop x ↔ x∈Sum.inl '' Set.univ := by
  rw [←Matroid.indep_singleton]
  cases x <;> simp [matroidRankTenLoopRepresentative,Matroid.sum_indep_iff,
    finiteUniformMatroid_indep_iff,Matroid.loopyOn_indep_iff,Set.preimage]

theorem matroidRankTenLoopRepresentative_loops (k ell : ℕ) :
    (matroidRankTenLoopRepresentative k ell).loops=Sum.inr '' Set.univ := by
  ext x
  have he : x∈(matroidRankTenLoopRepresentative k ell).E := by simp
  have h:=not_congr ((Matroid.not_isLoop_iff he).trans
    (matroidRankTenLoopRepresentative_nonloop_iff k ell x))
  cases x <;> simpa [Matroid.isLoop_iff] using h

theorem matroidRankTenLoopRepresentative_loop_card (k ell : ℕ) :
    (matroidRankTenLoopRepresentative k ell).loops.toFinset.card=ell := by
  rw [←Set.ncard_eq_toFinset_card',matroidRankTenLoopRepresentative_loops,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  simp

/-- The low-rank independence predicate is derived from the literal uniform
and loopy direct-sum construction. -/
theorem matroidRankTenLoopRepresentative_indep_iff (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankTenLoopRepresentative k ell).Indep I ↔
      I⊆Sum.inl '' Set.univ ∧ I.ncard≤10 := by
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
  rw [matroidRankTenLoopRepresentative,Matroid.sum_indep_iff,finiteUniformMatroid_indep_iff,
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

theorem matroidCorankTenCandidate_dual (n g : ℕ) (hg : 1≤g) :
    (matroidCorankTenCandidate n g)✶=matroidRankTenLoopRepresentative (g+9) (n-g-9) := by
  rw [matroidCorankTenCandidate,matroidSum_dual,
    finiteUniformMatroid_dual (g-1) Set.univ (by simp;omega),Matroid.freeOn_dual_eq]
  have he : (Set.univ:Set (Fin (g+9))).ncard-(g-1)=10 := by simp;omega
  rw [he]
  rfl

@[simp] theorem matroidCorankTenCandidate_ground (n g : ℕ) :
    (matroidCorankTenCandidate n g).E=Set.univ := by
  ext x
  cases x <;> simp [matroidCorankTenCandidate,Matroid.sum_ground]

theorem matroidCorankTenCandidate_ground_card (n g : ℕ) (hn : g+9≤n) :
    (matroidCorankTenCandidate n g).E.toFinset.card=n := by
  rw [matroidCorankTenCandidate_ground]
  simp only [Set.toFinset_univ,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
  omega

theorem matroidCorankTenCandidate_dual_rank (n g : ℕ) (hg : 1≤g) :
    (matroidCorankTenCandidate n g)✶.eRank=10 := by
  rw [matroidCorankTenCandidate_dual n g hg]
  exact matroidRankTenLoopRepresentative_rank _ _ (by omega)

theorem matroidCorankTenCandidate_rank (n g : ℕ) (hg : 1≤g) (hn : g+9≤n) :
    (matroidCorankTenCandidate n g).eRank=(n-10:ℕ) := by
  have h:=matroidRank_add_dual_rank (matroidCorankTenCandidate n g)
  rw [matroidCorankTenCandidate_dual_rank n g hg,matroidCorankTenCandidate_ground_card n g hn] at h
  have hr : (matroidCorankTenCandidate n g).eRank.toNat=n-10 := by
    simp only [ENat.toNat_ofNat] at h
    omega
  rw [←matroidRank_natCast (matroidCorankTenCandidate n g),hr]

theorem matroidUniformRankTen_flat_mass {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 10 → N.Indep I)
    (F : Finset α) (r : ℕ) (hr : r ≤ 9) (hF : F ∈ matroidRankFlatFinsets N r) :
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

theorem matroidRankTenLoopRepresentative_indep_nonloop (k ell : ℕ) (I : Set (Fin k ⊕ Fin ell)) :
    (matroidRankTenLoopRepresentative k ell).Indep I ↔
      I ⊆ (matroidRankTenLoopRepresentative k ell).E \ (matroidRankTenLoopRepresentative k ell).loops ∧
        I.ncard ≤ 10 := by
  rw [matroidRankTenLoopRepresentative_indep_iff]
  have h : (matroidRankTenLoopRepresentative k ell).E \ (matroidRankTenLoopRepresentative k ell).loops =
      Sum.inl '' Set.univ := by
    rw [matroidRankTenLoopRepresentative_ground, matroidRankTenLoopRepresentative_loops]
    ext x
    cases x <;> simp
  rw [h]

theorem matroidCorankTenCandidate_girth (n g : ℕ) (hg : 1≤g) (hn : g+9≤n) :
    matroidGirth (matroidCorankTenCandidate n g)=(g:ℕ∞) := by
  let N:=matroidRankTenLoopRepresentative (g+9) (n-g-9)
  have hr:=matroidRankTenLoopRepresentative_rank (g+9) (n-g-9) (by omega)
  have hs : (matroidRankFlatFinsets N 9).sup (matroidNonloopMass N)=9 := by
    have hm F (hF : F ∈ matroidRankFlatFinsets N 9) : matroidNonloopMass N F = 9 :=
      matroidUniformRankTen_flat_mass N
        (fun I hI hc => (matroidRankTenLoopRepresentative_indep_nonloop _ _ I).mpr ⟨hI,hc⟩)
        F 9 le_rfl hF
    have hrN : N.eRank=10 := hr
    have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr (by rw [hrN]; norm_num)
    rw [matroidHyperplaneFinsets_rank_ten N hr] at hne
    apply le_antisymm (Finset.sup_le (fun F hF => (hm F hF).le))
    obtain ⟨F,hF⟩ := hne
    exact (hm F hF).symm.le.trans (Finset.le_sup (f:=matroidNonloopMass N) hF)
  rw [matroidGirth_dual_rank_ten _ (matroidCorankTenCandidate_dual_rank n g hg),
    matroidCorankTenCandidate_ground_card n g hn,matroidCorankTenCandidate_dual n g hg,
    matroidRankTenLoopRepresentative_loop_card,hs]
  congr 1
  omega

private theorem corankTen_ground_indep_criterion {α : Type*} [Fintype α]
    (N : Matroid α) (hN : ∀ I : Set α, N.Indep I ↔ I ⊆ N.E \ N.loops ∧ I.ncard ≤ 10)
    (I : Set N.E) :
    (N.restrictSubtype N.E).Indep I ↔ (∀ x ∈ I, x.1 ∉ N.loops) ∧ I.ncard ≤ 10 := by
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
def matroidCorankTenCapNine_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 10) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 9).sup (matroidNonloopMass M✶) = 9) :
    MatroidGroundIso M (matroidCorankTenCandidate M.E.toFinset.card g) := by
  let n := M.E.toFinset.card
  let K := matroidRankTenLoopRepresentative (g + 9) (n - g - 9)
  have hn := (matroidCorankTen_actual_cap_data M hr g hG).2
  rw [hcap] at hn
  have hground : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  have hkg : K.E.ncard = (g + 9) + (n - g - 9) := by simp [K]
  have hkl : K.loops.ncard = n - g - 9 := by
    rw [Set.ncard_eq_toFinset_card']
    exact matroidRankTenLoopRepresentative_loop_card _ _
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
    rw [corankTen_ground_indep_criterion M✶ (matroidRankTen_cap_nine_indep_iff M✶ hr hcap.le),
      corankTen_ground_indep_criterion K (matroidRankTenLoopRepresentative_indep_nonloop _ _),
      Set.ncard_image_of_injective I e.injective]
    dsimp only [e]
    simp only [Set.forall_mem_image, ← matroidLoopPartitionEquiv_nonloop_iff M✶ K hP hL])
  have heq : K✶ = matroidCorankTenCandidate n g := by
    dsimp only [K]
    rw [← matroidCorankTenCandidate_dual n g hg, Matroid.dual_dual]
  have ep := ed.dual
  rw [Matroid.dual_dual, heq] at ep
  exact ep

private theorem corankTen_nonloop_indep_of_groundIso {α β : Type*} [Fintype α] [Fintype β]
    {N : Matroid α} {K : Matroid β} (e : MatroidGroundIso N K)
    (hK : ∀ I : Set β, K.Indep I ↔ I ⊆ K.E \ K.loops ∧ I.ncard ≤ 10)
    (I : Set α) (hI : I ⊆ N.E \ N.loops) (hc : I.ncard ≤ 10) : N.Indep I := by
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
  rw [corankTen_ground_indep_criterion K hK]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hnx : N.IsNonloop x.1 := (Matroid.not_isLoop_iff x.2).mp (hI hx).2
    exact ((e.nonloop_iff x).mp hnx).not_isLoop
  · rwa [Set.ncard_image_of_injective J e.toEquiv.injective, ← hJc]

theorem matroidCorankTen_cap_nine_iff_candidate_groundIso {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 10) (g : ℕ) (hg : 1 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) :
    (matroidRankFlatFinsets M✶ 9).sup (matroidNonloopMass M✶) = 9 ↔
      Nonempty (MatroidGroundIso M (matroidCorankTenCandidate M.E.toFinset.card g)) := by
  constructor
  · exact fun h => ⟨matroidCorankTenCapNine_groundIso M hr g hg hG h⟩
  · rintro ⟨e⟩
    have ed := e.dual
    rw [matroidCorankTenCandidate_dual _ g hg] at ed
    refine le_antisymm (Finset.sup_le ?_) (matroidCorankTen_actual_cap_data M hr g hG).1
    intro F hF
    exact (matroidUniformRankTen_flat_mass M✶
      (corankTen_nonloop_indep_of_groundIso ed (matroidRankTenLoopRepresentative_indep_nonloop _ _))
      F 9 le_rfl hF).le


/-- All low-rank flats of a uniform nonloop support are counted exactly
by its subsets of the indicated cardinality, including inside a flat. -/
theorem matroidUniformRankTen_flatsBelow_card {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 10 → N.Indep I)
    (F : Finset α) (hF : N.IsFlat (F:Set α)) (r : ℕ) (hr : r≤9) :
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
      exact matroidUniformRankTen_flat_mass N hI G r hr hGr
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
          matroidUniformRankTen_flat_mass N hI G r hr hGr,hSc]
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

theorem matroidUniformRankTen_rankFlats_card {α : Type*} [Fintype α]
    (N : Matroid α) (hI : ∀ I : Set α, I ⊆ N.E \ N.loops → I.ncard ≤ 10 → N.Indep I)
    (r : ℕ) (hr : r≤9) :
    (matroidRankFlatFinsets N r).card = (matroidNonloopMass N N.E.toFinset).choose r := by
  simpa only [matroidFlatsBelow_ground] using
    matroidUniformRankTen_flatsBelow_card N hI N.E.toFinset (matroidGround_isFlat_finset N) r hr

/-- A flat with nonloop mass equal to its rank has a unique spanning
nonloop subset, namely its entire nonloop part. -/
private theorem rankTen_supportTransform_of_mass_eq_rank {α : Type*} [Fintype α]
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

def corankTenUniformSphereValue (n ell : ℕ) : ℚ :=
  let m := n-ell
  let v := fun t => matroidFlatContribution n (ell+t)-matroidFlatContribution n ell
  matroidBooleanBeta n - matroidFlatContribution n ell -
    (∑ j ∈ Finset.range 9, (m.choose (j+1):ℚ)*matroidGridDelta v (j+1) 0) +
    (2:ℚ)^ell*(m.choose 9:ℚ)*((m-10).choose 3:ℚ)

/-- The uniform/free value is the binomial sum of the unit differences
of the actual flat contribution, with its rank-nine circuit correction. -/
theorem matroidSphereCount_uniform_rank_ten_dual {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=10)
    (hI : ∀ I : Set α, I ⊆ M✶.E \ M✶.loops → I.ncard ≤ 10 → M✶.Indep I) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      corankTenUniformSphereValue M.E.toFinset.card M✶.loops.toFinset.card := by
  rw [matroidSphereCount_dual_rank_ten_incidence M hr]
  dsimp only
  let N := M✶
  let n := M.E.toFinset.card
  let l := N.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  have hv0 : v 0 = 0 := by simp [v]
  have hmass : matroidNonloopMass N N.E.toFinset = n-l := by
    have h := matroidFlat_card_eq_loopMass N N.E.toFinset (matroidGround_isFlat_finset N)
    have hn : N.E.toFinset.card = n := congrArg Finset.card (Set.toFinset_congr M.dual_ground)
    change N.E.toFinset.card = l + matroidNonloopMass N N.E.toFinset at h
    omega
  have hc (r : ℕ) (hh : r≤9) : (matroidRankFlatFinsets N r).card = (n-l).choose r := by
    rw [matroidUniformRankTen_rankFlats_card N hI r hh,hmass]
  have hdelta (r : ℕ) (hh : r≤9) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N r)
      (w : ℕ → ℚ) :
      matroidRemainderLinear w (matroidSupportTransform N F) = matroidGridDelta w r 0 := by
    obtain ⟨hflat,hRank⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
    rw [rankTen_supportTransform_of_mass_eq_rank N F hflat r hRank
      (matroidUniformRankTen_flat_mass N hI F r hh hF)]
    simpa only [pow_zero,one_mul] using matroidRemainderLinear_delta w r 0
  have layer (r : ℕ) (hh : r≤9) (φ : Finset α → ℚ)
      (hφ : ∀ F ∈ matroidRankFlatFinsets N r,
        φ F = matroidRemainderLinear v (matroidSupportTransform N F)) :
      (∑ F ∈ matroidRankFlatFinsets N r, φ F) =
        ((n-l).choose r:ℚ)*matroidGridDelta v r 0 := by
    have hsum := Finset.sum_congr (rfl : matroidRankFlatFinsets N r = _)
      (fun F hF => (hφ F hF).trans (hdelta r hh F hF v))
    rw [hsum,Finset.sum_const,nsmul_eq_mul,hc r hh]
  have hcorr : (∑ F ∈ matroidRankFlatFinsets N 9,
      ((n-F.card-1).choose 3:ℚ)*matroidRankNineSigma N F) =
      ((n-l).choose 9:ℚ)*((n-l-10).choose 3:ℚ) := by
    rw [← hc 9 le_rfl, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro F hF
    have hcard := matroidFlat_card_eq_loopMass N F ((mem_matroidRankFlatFinsets N 9 F).mp hF).1
    rw [matroidUniformRankTen_flat_mass N hI F 9 le_rfl hF] at hcard
    have hs : matroidRankNineSigma N F = 1 := by
      unfold matroidRankNineSigma
      rw [matroidRankNineValue_eq_supportTransform N matroidNonemptyChoice (by simp [matroidNonemptyChoice])
        F hF, hdelta 9 le_rfl F hF]
      norm_num [matroidGridDelta,matroidNonemptyChoice]
    rw [hs,mul_one,show n-F.card-1=n-l-10 by omega]
  change matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankNineValue N v +
    (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets N 9,
      ((n-F.card-1).choose 3:ℚ)*matroidRankNineSigma N F) = _
  unfold matroidThroughRankNineValue matroidThroughRankEightValue matroidThroughRankSevenValue matroidThroughRankSixValue matroidThroughRankFiveValue matroidThroughRankFourValue
    matroidThroughRankThreeValue matroidThroughRankTwoValue
  rw [layer 1 (by decide) _ (matroidRankOneValue_eq_supportTransform N v hv0),
    layer 2 (by decide) _ (matroidRankTwoValue_eq_supportTransform N v hv0),
    layer 3 (by decide) _ (matroidRankThreeValue_eq_supportTransform N v hv0),
    layer 4 (by decide) _ (matroidRankFourValue_eq_supportTransform N v hv0),
    layer 5 (by decide) _ (matroidRankFiveValue_eq_supportTransform N v hv0),
    layer 6 (by decide) _ (matroidRankSixValue_eq_supportTransform N v hv0),
    layer 7 (by decide) _ (matroidRankSevenValue_eq_supportTransform N v hv0),
    layer 8 (by decide) _ (matroidRankEightValue_eq_supportTransform N v hv0),
    layer 9 le_rfl _ (matroidRankNineValue_eq_supportTransform N v hv0), hcorr]
  unfold corankTenUniformSphereValue
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd]
  ring

theorem matroidCorankTenCandidate_sphere_value (n g : ℕ) (hg : 1≤g) (hn : g+9≤n) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankTenCandidate n g)) : ℚ) =
      corankTenUniformSphereValue n (n-g-9) := by
  rw [matroidSphereCount_uniform_rank_ten_dual _ (matroidCorankTenCandidate_dual_rank n g hg)]
  · rw [matroidCorankTenCandidate_ground_card n g hn,matroidCorankTenCandidate_dual n g hg,
      matroidRankTenLoopRepresentative_loop_card]
  · rw [matroidCorankTenCandidate_dual n g hg]
    intro I hI hc
    exact (matroidRankTenLoopRepresentative_indep_nonloop _ _ I).mpr ⟨hI,hc⟩

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_ten_candidate_value (n g : ℕ)
    (hg : 1≤g) (hn : g+9≤n) :
    (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidCorankTenCandidate n g))))) : ℚ) =
      corankTenUniformSphereValue n (n-g-9) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
    (matroidIndependenceFamily_nonempty _)]
  exact matroidCorankTenCandidate_sphere_value n g hg hn

/-- The minimal actual rank-nine hyperplane cap realizes exactly the
literal uniform/free candidate on the actual ground. -/
theorem matroidSphereCount_corank_ten_cap_nine_eq_candidate {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=10) (g : ℕ) (hg : 1≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 9).sup (matroidNonloopMass M✶)=9) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankTenCandidate M.E.toFinset.card g)) : ℚ) := by
  have h := (matroidCorankTen_actual_cap_data M hr g hG).2
  rw [hcap] at h
  rw [matroidSphereCount_uniform_rank_ten_dual M hr
    (fun I hi hc => (matroidRankTen_cap_nine_indep_iff M✶ hr hcap.le I).mpr ⟨hi,hc⟩),
    matroidCorankTenCandidate_sphere_value _ g hg (by omega)]
  congr 1
  omega

theorem matroidScaleTwoRipsIntegralH3_finrank_corank_ten_cap_nine_eq_candidate
    {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=10) (g : ℕ) (hg : 1≤g) (hG : matroidGirth M=(g:ℕ∞))
    (hcap : (matroidRankFlatFinsets M✶ 9).sup (matroidNonloopMass M✶)=9) :
    let Mstar := matroidCorankTenCandidate M.E.toFinset.card g
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ) =
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar)))) : ℚ) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_ten_cap_nine_eq_candidate M hr g hg hG hcap

end
end DaisyRips
