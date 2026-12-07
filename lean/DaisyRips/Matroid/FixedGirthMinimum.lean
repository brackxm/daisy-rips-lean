/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GirthLayers
import DaisyRips.Matroid.HyperplaneCap
import DaisyRips.Matroid.UniformFreeRepresentative
import DaisyRips.Matroid.CircuitModels

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β
private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

private def uniformLoopSum (c p d : ℕ) : Matroid (Fin (c+p) ⊕ Fin d) :=
  (finiteUniformMatroid c (Set.univ : Set (Fin (c+p)))).sum (Matroid.loopyOn Set.univ)

private theorem candidate_dual (c p d : ℕ) :
    (matroidFixedGirthCandidate c p d)✶ = uniformLoopSum c p d := by
  rw [matroidFixedGirthCandidate, matroidSum_dual, finiteUniformMatroid_dual p Set.univ
    (by simp), Matroid.freeOn_dual_eq]
  have he : (Set.univ : Set (Fin (c+p))).ncard - p = c := by simp
  rw [he]
  rfl

theorem matroidFixedGirthCandidate_ground_card (c p d : ℕ) :
    (matroidFixedGirthCandidate c p d).E.toFinset.card = c+p+d := by
  simp

theorem matroidFixedGirthCandidate_dual_rank (c p d : ℕ) :
    (matroidFixedGirthCandidate c p d)✶.eRank = (c : ℕ∞) := by
  rw [candidate_dual, uniformLoopSum, matroidSum_loopy_eRank,
    finiteUniformMatroid_eRank c Set.univ (by simp)]

theorem matroidFixedGirthCandidate_rank (c p d : ℕ) :
    (matroidFixedGirthCandidate c p d).eRank = ((p+d : ℕ) : ℕ∞) := by
  let K := matroidFixedGirthCandidate c p d
  have h := matroidRank_add_dual_rank K
  change K.eRank.toNat + (matroidFixedGirthCandidate c p d)✶.eRank.toNat =
    (matroidFixedGirthCandidate c p d).E.toFinset.card at h
  rw [matroidFixedGirthCandidate_ground_card, matroidFixedGirthCandidate_dual_rank,
    ENat.toNat_natCast] at h
  have he : K.eRank.toNat = p+d := by omega
  rw [← matroidRank_natCast K, he]

theorem matroidFixedGirthCandidate_girth (c p d : ℕ) (hc : 0 < c) :
    matroidGirth (matroidFixedGirthCandidate c p d) = ((p+1 : ℕ) : ℕ∞) := by
  let K := matroidFixedGirthCandidate c p d
  have hr : 0 < K✶.eRank.toNat := by
    simpa only [K, matroidFixedGirthCandidate_dual_rank, ENat.toNat_natCast] using hc
  obtain ⟨C, hC⟩ := (matroidCircuitFinsets_nonempty_iff_dual_rank_pos K).mpr hr
  change matroidGirth K = _
  apply le_antisymm
  · have h := matroidGirth_le_circuit_card K C ((mem_matroidCircuitFinsets K C).mp hC)
    rw [matroidFixedGirthCandidate_circuit_card c p d C hC] at h
    exact h
  · apply Finset.le_inf_iff.mpr
    intro T hT
    rw [matroidFixedGirthCandidate_circuit_card c p d T hT]

private theorem uniformLoopSum_ground (c p d : ℕ) :
    (uniformLoopSum c p d).E = Set.univ := by
  rw [← candidate_dual, Matroid.dual_ground, matroidFixedGirthCandidate_ground]

private theorem uniformLoopSum_loops (c p d : ℕ) (hc : 0 < c) :
    (uniformLoopSum c p d).loops = Sum.inr '' Set.univ := by
  let K := uniformLoopSum c p d
  have hn (x : Fin (c+p) ⊕ Fin d) : K.IsNonloop x ↔ x ∈ Sum.inl '' Set.univ := by
    rw [← Matroid.indep_singleton]
    cases x <;> simp [K, uniformLoopSum, Matroid.sum_indep_iff, finiteUniformMatroid_indep_iff,
      Matroid.loopyOn_indep_iff, Set.preimage, Nat.one_le_iff_ne_zero, hc.ne']
  ext x
  have he : x ∈ K.E := by rw [uniformLoopSum_ground]; simp
  have h := not_congr ((Matroid.not_isLoop_iff he).trans (hn x))
  cases x <;> simpa [Matroid.isLoop_iff] using h

private theorem uniformLoopSum_indep_iff (c p d : ℕ) (hc : 0 < c)
    (I : Set (Fin (c+p) ⊕ Fin d)) :
    (uniformLoopSum c p d).Indep I ↔
      I ⊆ (uniformLoopSum c p d).E \ (uniformLoopSum c p d).loops ∧ I.ncard ≤ c := by
  have hleft : (uniformLoopSum c p d).E \ (uniformLoopSum c p d).loops = Sum.inl '' Set.univ := by
    rw [uniformLoopSum_ground, uniformLoopSum_loops c p d hc]
    ext x
    cases x <;> simp
  have hright : Sum.inr ⁻¹' I = (∅ : Set (Fin d)) ↔ I ⊆ Sum.inl '' Set.univ := by
    constructor
    · intro he x hx
      cases x with
      | inl x => simp
      | inr x =>
        have hm : x ∈ Sum.inr ⁻¹' I := hx
        rw [he] at hm
        exact False.elim hm
    · intro hs
      ext x
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨y, _, hy⟩ := hs hx
      cases hy
  have hcard (hs : I ⊆ Sum.inl '' (Set.univ : Set (Fin (c+p)))) :
      (Sum.inl ⁻¹' I : Set (Fin (c+p))).ncard = I.ncard := by
    have he : Sum.inl '' (Sum.inl ⁻¹' I : Set (Fin (c+p))) = I := by
      apply Set.Subset.antisymm
      · exact Set.image_preimage_subset _ _
      · intro x hx
        obtain ⟨y, _, rfl⟩ := hs hx
        exact ⟨y, hx, rfl⟩
    calc
      _ = (Sum.inl '' (Sum.inl ⁻¹' I : Set (Fin (c+p)))).ncard :=
        (Set.ncard_image_of_injective _ Sum.inl_injective).symm
      _ = _ := congrArg Set.ncard he
  rw [hleft]
  rw [uniformLoopSum, Matroid.sum_indep_iff, finiteUniformMatroid_indep_iff,
    Matroid.loopyOn_indep_iff, hright]
  simp only [Set.subset_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, hcard h2 ▸ h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [hcard h1], h1⟩

private theorem ground_indep_iff_uniform {α : Type*} [Fintype α]
    (M : Matroid α) (c : ℕ)
    (hM : ∀ I : Set α, M.Indep I ↔ I ⊆ M.E \ M.loops ∧ I.ncard ≤ c)
    (I : Set M.E) :
    (M.restrictSubtype M.E).Indep I ↔ (∀ x ∈ I, x.1 ∉ M.loops) ∧ I.ncard ≤ c := by
  rw [Matroid.restrictSubtype_indep_iff, hM, Set.ncard_image_of_injective I Subtype.val_injective]
  constructor
  · rintro ⟨hI, hcard⟩
    exact ⟨fun x hx => (hI ⟨x, hx, rfl⟩).2, hcard⟩
  · rintro ⟨hI, hc⟩
    refine ⟨?_, hc⟩
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y.2, hI y hy⟩

/-- The minimum basis layer supplies enough primal coloops to force the
least possible dual cap, which identifies the actual ground isomorphism. -/
theorem matroidFixedGirthCandidate_groundIso_of_coloop_lower {α : Type*} [Fintype α]
    (M : Matroid α) (c p d : ℕ) (hc : 0 < c)
    (hn : M.E.toFinset.card = c+p+d) (hr : M✶.eRank.toNat = c)
    (hG : matroidGirth M = ((p+1 : ℕ) : ℕ∞)) (hd : d ≤ M.coloops.toFinset.card) :
    Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c p d)) := by
  let K := uniformLoopSum c p d
  have hcr : M✶.eRank.toNat = c-1+1 := by omega
  obtain ⟨hcap, hm⟩ := matroidDualCap_data M (c-1) (p+1) hcr hG
  rw [Matroid.dual_loops] at hm
  have hL : M.coloops.toFinset.card = d := by omega
  have hC : matroidHyperplaneCap M✶ ≤ c-1 := by omega
  have hLK : K.loops.ncard = d := by
    rw [show K.loops = Sum.inr '' Set.univ from uniformLoopSum_loops c p d hc,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    simp
  have hL' : M✶.loops.ncard = K.loops.ncard := by
    rw [hLK, Matroid.dual_loops, Set.ncard_eq_toFinset_card', hL]
  have hEK : K.E.ncard = c+p+d := by
    rw [show K.E = Set.univ from uniformLoopSum_ground c p d]
    simp
  have hEM : M✶.E.ncard = c+p+d := by
    rwa [Matroid.dual_ground, Set.ncard_eq_toFinset_card']
  have hP : (M✶.E \ M✶.loops).ncard = (K.E \ K.loops).ncard := by
    rw [Set.ncard_sdiff M✶.loops_subset_ground, Set.ncard_sdiff K.loops_subset_ground,
      hEM, hEK, hL']
  let e := matroidLoopPartitionEquiv M✶ K hP hL'
  have hMInd (I : Set α) : M✶.Indep I ↔ I ⊆ M✶.E \ M✶.loops ∧ I.ncard ≤ c := by
    have h' := matroidIndep_iff_nonloop_of_cap_le M✶ (c-1) hcr hC I
    simpa only [show c-1+1=c by omega] using h'
  have ed : MatroidGroundIso M✶ K := MatroidGroundIso.ofIndepEquiv M✶ K e (by
    intro I
    rw [ground_indep_iff_uniform M✶ c hMInd,
      ground_indep_iff_uniform K c (uniformLoopSum_indep_iff c p d hc),
      Set.ncard_image_of_injective I e.injective]
    dsimp only [e]
    simp only [Set.forall_mem_image, ← matroidLoopPartitionEquiv_nonloop_iff M✶ K hP hL'])
  have ep := ed.dual
  have heq : K✶ = matroidFixedGirthCandidate c p d := by
    change (uniformLoopSum c p d)✶ = _
    rw [← candidate_dual c p d, Matroid.dual_dual]
  rw [Matroid.dual_dual, heq] at ep
  exact ⟨ep⟩

private theorem subtype_image_preimage {α : Type*} {E S : Set α} (h : S ⊆ E) :
    Subtype.val '' (Subtype.val ⁻¹' S : Set E) = S :=
  Set.Subset.antisymm (Set.image_preimage_subset _ _) fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩

private def independentLayerGroundEquiv {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    ↥(matroidIndependentLayerFinsets M k) ≃
      {I : Set M.E // (M.restrictSubtype M.E).Indep I ∧ I.ncard = k} where
  toFun S := by
    obtain ⟨hS, hc⟩ := (mem_matroidIndependentLayerFinsets M k S.1).mp S.2
    let I : Set M.E := Subtype.val ⁻¹' (S.1 : Set α)
    have he : Subtype.val '' I = (S.1 : Set α) := subtype_image_preimage hS.subset_ground
    have hI := Set.ncard_image_of_injective I Subtype.val_injective
    rw [he, Set.ncard_eq_toFinset_card', Finset.toFinset_coe, hc] at hI
    exact ⟨I, by rwa [Matroid.restrictSubtype_indep_iff, he], hI.symm⟩
  invFun I := by
    let S : Set α := Subtype.val '' I.1
    have hS : M.Indep S := Matroid.restrictSubtype_indep_iff.mp I.2.1
    have hc : S.toFinset.card = k := by
      rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
      exact I.2.2
    exact ⟨S.toFinset, (mem_matroidIndependentLayerFinsets M k _).mpr
      ⟨by simpa only [Set.coe_toFinset] using hS, hc⟩⟩
  left_inv S := by
    apply Subtype.ext
    change (Subtype.val '' (Subtype.val ⁻¹' (S.1 : Set α) : Set M.E)).toFinset = S.1
    apply Finset.coe_injective
    rw [Set.coe_toFinset, subtype_image_preimage ((mem_matroidIndependentLayerFinsets M k S.1).mp S.2).1.subset_ground]
  right_inv I := by
    apply Subtype.ext
    change (Subtype.val ⁻¹' (↑((Subtype.val '' I.1 : Set α).toFinset) : Set α) : Set M.E) = I.1
    rw [Set.coe_toFinset, Set.preimage_image_eq _ Subtype.val_injective]

theorem MatroidGroundIso.independentLayerCount_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidGroundIso M N) (k : ℕ) :
    matroidIndependentLayerCount M k = matroidIndependentLayerCount N k := by
  let f : {I : Set M.E // (M.restrictSubtype M.E).Indep I ∧ I.ncard = k} ≃
      {J : Set N.E // (N.restrictSubtype N.E).Indep J ∧ J.ncard = k} :=
    { toFun := fun I => ⟨e.toEquiv '' I.1, (e.indep_iff I.1).mp I.2.1,
        (Set.ncard_image_of_injective _ e.toEquiv.injective).trans I.2.2⟩
      invFun := fun J => ⟨e.toEquiv.symm '' J.1, (e.symm.indep_iff J.1).mp J.2.1,
        (Set.ncard_image_of_injective _ e.toEquiv.symm.injective).trans J.2.2⟩
      left_inv := fun I => Subtype.ext (by simp)
      right_inv := fun I => Subtype.ext (by simp) }
  have h := Nat.card_congr ((independentLayerGroundEquiv M k).trans
    (f.trans (independentLayerGroundEquiv N k).symm))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, matroidIndependentLayerCount] using h

private theorem circuit_card_of_groundIso {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidGroundIso M N)
    (C : Finset α) (hC : M.IsCircuit (C : Set α)) :
    ∃ T ∈ matroidCircuitFinsets N, T.card = C.card := by
  let f : M.E → β := Subtype.val ∘ e.toEquiv
  have hf : Function.Injective f := Subtype.val_injective.comp e.toEquiv.injective
  have hrel (I : Set M.E) : M.Indep (Subtype.val '' I) ↔ N.Indep (f '' I) := by
    rw [show f '' I = Subtype.val '' (e.toEquiv '' I) from Set.image_comp _ _ _]
    simpa only [Matroid.restrictSubtype_indep_iff] using e.indep_iff I
  let J : Set M.E := Subtype.val ⁻¹' (C : Set α)
  have hJ : Subtype.val '' J = (C : Set α) := subtype_image_preimage hC.subset_ground
  let S := f '' J
  have hE : S ⊆ N.E := fun _ ⟨x, _, hx⟩ => hx ▸ (e.toEquiv x).2
  have hnot : ¬ N.Indep S := fun h => hC.not_indep (hJ ▸ (hrel J).mpr h)
  have hNS : N.IsCircuit S := by
    apply Matroid.isCircuit_iff.mpr
    refine ⟨(Matroid.not_indep_iff hE).mp hnot, ?_⟩
    intro T hT hTS
    let I := e.toEquiv.symm '' (Subtype.val ⁻¹' T : Set N.E)
    have he : f '' I = T := by
      have he' : e.toEquiv '' I = (Subtype.val ⁻¹' T : Set N.E) := by
        simp [I]
      rw [show f '' I = Subtype.val '' (e.toEquiv '' I) from Set.image_comp _ _ _, he']
      exact subtype_image_preimage hT.subset_ground
    have hIJ : I ⊆ J := (Set.image_subset_image_iff hf).mp (he.symm ▸ hTS)
    have hm : Subtype.val '' I ⊆ (C : Set α) := hJ ▸ Set.image_mono hIJ
    have hd : ¬ M.Indep (Subtype.val '' I) := fun h => hT.not_indep (he ▸ (hrel I).mp h)
    have hEq := hC.eq_of_not_indep_subset hd hm
    have hI : I = J := (Set.image_injective.mpr Subtype.val_injective) (hEq.trans hJ.symm)
    rw [← he, hI]
  refine ⟨S.toFinset, (mem_matroidCircuitFinsets N _).mpr (by simpa using hNS), ?_⟩
  rw [← Set.ncard_eq_toFinset_card', show S = f '' J from rfl, Set.ncard_image_of_injective _ hf,
    ← Set.ncard_image_of_injective J Subtype.val_injective, hJ, Set.ncard_eq_toFinset_card',
    Finset.toFinset_coe]

private theorem groundIso_girth_le {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidGroundIso M N) :
    matroidGirth M ≤ matroidGirth N := by
  apply Finset.le_inf_iff.mpr
  intro C hC
  obtain ⟨D, hD, hCard⟩ := circuit_card_of_groundIso e.symm C
    ((mem_matroidCircuitFinsets N C).mp hC)
  rw [← hCard]
  exact Finset.inf_le hD

/-- Ground isomorphisms preserve the minimum circuit size, including infinite girth. -/
theorem MatroidGroundIso.girth_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidGroundIso M N) :
    matroidGirth M = matroidGirth N :=
  le_antisymm (groundIso_girth_le e) (groundIso_girth_le e.symm)

/-- Every term in the sphere-count formula vanishes below rank three. -/
theorem matroidSphereCount_eq_zero_of_rank_lt_three {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M.eRank.toNat < 3) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) = 0 := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula]
  have hI : faceSizeSphereCount (matroidIndependenceFamily M) = 0 := by
    unfold faceSizeSphereCount
    apply Finset.sum_eq_zero
    intro I hI
    have hi := matroidIndep_card_le_rank M I
      ((mem_matroidIndependenceFamily M I).mp (Set.mem_toFinset.mp hI))
    simp [Nat.choose_eq_zero_of_lt (by omega : I.card < 3),
      Nat.choose_eq_zero_of_lt (by omega : I.card-1 < 3)]
  have hC : (∑ C ∈ matroidCircuitFinsets M,
      (C.card-1).choose 3 * matroidCircuitContractionCount M C) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    obtain ⟨e, he⟩ := ((mem_matroidCircuitFinsets M C).mp hC).nonempty
    have hi : M.Indep (↑(C.erase e) : Set α) := by
      rw [Finset.coe_erase]
      exact ((mem_matroidCircuitFinsets M C).mp hC).sdiff_singleton_indep (by simpa using he)
    have hc := matroidIndep_card_le_rank M (C.erase e) hi
    rw [Finset.card_erase_of_mem he] at hc
    simp [Nat.choose_eq_zero_of_lt (hc.trans_lt hr)]
  rw [hI, hC, add_zero]

/-- The uniform/free minimum at every positive finite girth. Below rank
three every matroid has sphere count zero. At rank at least three equality
characterizes ground isomorphism to the candidate. -/
theorem matroidSphereCount_fixedGirth_minimum_all {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (g : ℕ) (hg : 0 < g) (hG : matroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g-1
    let d := M.eRank.toNat-p
    let Mstar := matroidFixedGirthCandidate c p d
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    let bstar := explicitGlobalSphereCount (matroidIndependenceFamily Mstar)
    (bstar : ℚ) ≤ (b : ℚ) ∧
      ((b : ℚ) = (bstar : ℚ) ↔ M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M Mstar)) := by
  let c := M✶.eRank.toNat
  let p := g-1
  let d := M.eRank.toNat-p
  let K := matroidFixedGirthCandidate c p d
  change (explicitGlobalSphereCount (matroidIndependenceFamily K) : ℚ) ≤
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily K) : ℚ) ↔ M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M K))
  have hc : 0 < c := by
    by_contra! h
    have hz : M✶.eRank = 0 := by
      rw [← matroidRank_natCast M✶]
      change (c : ℕ∞) = 0
      simp [show c = 0 by omega]
    have htop := (matroidGirth_eq_top_iff_dual_rank_zero M).mpr hz
    rw [hG] at htop
    simp at htop
  have hpg : p+1 = g := by dsimp only [p]; omega
  have hcap := (matroidDualCap_data M (c-1) g (by change c = _; omega) hG).2
  have hp : p ≤ M.E.toFinset.card := by omega
  have hC (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) : g ≤ C.card := by
    have h := matroidGirth_le_circuit_card M C ((mem_matroidCircuitFinsets M C).mp hC)
    rw [hG] at h
    exact_mod_cast h
  have hs : matroidSmallSetsIndependent M p := by
    intro I hI hi
    exact matroidIndep_of_card_lt_circuits M hC I hI (by omega)
  obtain ⟨I, hI, hi⟩ := Finset.exists_subset_card_eq hp
  have hpr : p ≤ M.eRank.toNat := hi ▸ (matroidIndep_card_le_rank M I (hs I hI hi.le))
  have hr : M.eRank.toNat = p+d := by dsimp only [d]; omega
  have hn : M.E.toFinset.card = c+p+d := by
    have h := matroidRank_add_dual_rank M
    change M.eRank.toNat+c = _ at h
    omega
  have hK : K.E.toFinset.card = M.E.toFinset.card :=
    (matroidFixedGirthCandidate_ground_card c p d).trans hn.symm
  have hKc (C : Finset (Fin (c+p) ⊕ Fin d)) (hC : C ∈ matroidCircuitFinsets K) : C.card = g :=
    (matroidFixedGirthCandidate_circuit_card c p d C hC).trans hpg
  have hL (k : ℕ) : matroidIndependentLayerCount K k ≤ matroidIndependentLayerCount M k := by
    rw [show matroidIndependentLayerCount K k = (matroidGirthLayerPolynomial c p d).coeff k
      from matroidFixedGirthCandidate_layerCount c p d k]
    exact matroidGirthLayerPolynomial_coeff_le M c p d hn hr hs k
  obtain ⟨hmin, hcount⟩ := matroidSphereCount_le_of_independentLayerCounts_of_girth M K hK hC hKc hL
  refine ⟨hmin, ?_, ?_⟩
  · intro hEq
    by_cases hlow : M.eRank.toNat < 3
    · exact Or.inl hlow
    right
    have hbr := (hcount hEq.symm (p+d) (by omega) (by omega)).symm
    change matroidIndependentLayerCount M (p+d) =
      matroidIndependentLayerCount (matroidFixedGirthCandidate c p d) (p+d) at hbr
    rw [matroidFixedGirthCandidate_layerCount, matroidGirthLayerPolynomial_coeff_rank] at hbr
    exact matroidFixedGirthCandidate_groundIso_of_coloop_lower M c p d hc hn rfl
      (by rw [hpg]; exact hG) (matroidGirthMinimumBasis_coloops M c p d hn hr hs hbr)
  · rintro (hlow | hIso)
    · have hlowK : K.eRank.toNat < 3 := by
        simpa [K, matroidFixedGirthCandidate_rank, ← hr] using hlow
      rw [matroidSphereCount_eq_zero_of_rank_lt_three M hlow,
        matroidSphereCount_eq_zero_of_rank_lt_three K hlowK]
    · obtain ⟨e⟩ := hIso
      have hMc (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) : C.card = g := by
        obtain ⟨T, hT, ht⟩ := circuit_card_of_groundIso e C ((mem_matroidCircuitFinsets M C).mp hC)
        exact ht.symm.trans (hKc T hT)
      have hrev := matroidSphereCount_le_of_independentLayerCounts_of_girth K M hK.symm
        (fun C hC => (hKc C hC).ge) hMc (fun k => (e.independentLayerCount_eq k).le)
      exact le_antisymm hrev.1 hmin

/-- At any corank the uniform/free matroid minimizes the scale-two Rips
sphere count at fixed ground size, rank, and finite girth at least four.
The equality criterion is a ground isomorphism to the literal candidate. -/
theorem matroidSphereCount_fixedGirth_minimum {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g-1
    let d := M.eRank.toNat-p
    let Mstar := matroidFixedGirthCandidate c p d
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    let bstar := explicitGlobalSphereCount (matroidIndependenceFamily Mstar)
    (bstar : ℚ) ≤ (b : ℚ) ∧
      ((b : ℚ) = (bstar : ℚ) ↔ Nonempty (MatroidGroundIso M Mstar)) := by
  have h := matroidSphereCount_fixedGirth_minimum_all M g (by omega) hG
  refine ⟨h.1, ?_⟩
  have hr : 3 ≤ M.eRank.toNat := by
    have hne : (matroidCircuitFinsets M).Nonempty := by
      by_contra! he
      have ht : matroidGirth M = ⊤ := by
        unfold matroidGirth
        rw [he, Finset.inf_empty]
      rw [hG] at ht
      simp at ht
    obtain ⟨C, hC⟩ := hne
    have hle := matroidGirth_le_circuit_card M C ((mem_matroidCircuitFinsets M C).mp hC)
    rw [hG] at hle
    have hgc : g ≤ C.card := by exact_mod_cast hle
    obtain ⟨e, he⟩ := ((mem_matroidCircuitFinsets M C).mp hC).nonempty
    have hi : M.Indep (↑(C.erase e) : Set α) := by
      rw [Finset.coe_erase]
      exact ((mem_matroidCircuitFinsets M C).mp hC).sdiff_singleton_indep (by simpa using he)
    have hc := matroidIndep_card_le_rank M (C.erase e) hi
    rw [Finset.card_erase_of_mem he] at hc
    omega
  simpa [Nat.not_lt.mpr hr] using h.2

theorem matroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum
    {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) (g : ℕ) (hg : 4 ≤ g) (hG : matroidGirth M = (g : ℕ∞)) :
    let Mstar := matroidFixedGirthCandidate M✶.eRank.toNat (g-1) (M.eRank.toNat-(g-1))
    let h := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))))
    let hstar := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar))))
    (hstar : ℚ) ≤ (h : ℚ) ∧
      ((h : ℚ) = (hstar : ℚ) ↔ Nonempty (MatroidGroundIso M Mstar)) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
      (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_fixedGirth_minimum M g hg hG

theorem matroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum_all
    {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) (g : ℕ) (hg : 0 < g) (hG : matroidGirth M = (g : ℕ∞)) :
    let Mstar := matroidFixedGirthCandidate M✶.eRank.toNat (g-1) (M.eRank.toNat-(g-1))
    let h := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))))
    let hstar := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily Mstar))))
    (hstar : ℚ) ≤ (h : ℚ) ∧
      ((h : ℚ) = (hstar : ℚ) ↔ M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M Mstar)) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
      (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_fixedGirth_minimum_all M g hg hG

end

end DaisyRips
