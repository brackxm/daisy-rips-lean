/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ParallelPairCoreTutte

open scoped Classical Matroid

namespace DaisyRips

private theorem indep_iff_inter_of_rank_partition {α : Type} [Fintype α] (M : Matroid α)
    {X Y : Finset α} (hd : Disjoint X Y) (hu : X ∪ Y = M.E.toFinset)
    (hr : M.eRank.toNat = matroidFinsetRank M X + matroidFinsetRank M Y)
    {I : Set α} (hI : I ⊆ M.E) :
    M.Indep I ↔ M.Indep (I ∩ (X : Set α)) ∧ M.Indep (I ∩ (Y : Set α)) := by
  let W := (Set.toFinite I).toFinset
  have hW : (W : Set α) = I := Set.Finite.coe_toFinset _
  have hWU : W ⊆ X ∪ Y := by rw [hu]; intro w hw; exact Set.mem_toFinset.mpr (hI (hW ▸ hw))
  have hpart := matroidFinsetRank_partition M hd hWU
    (by rw [hu, matroidFinsetRank_ground, hr])
  have hc : W.card = (W ∩ X).card + (W ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hWU]
  have h₁ := matroidFinsetRank_le_card M (W ∩ X)
  have h₂ := matroidFinsetRank_le_card M (W ∩ Y)
  rw [← hW, ← Finset.coe_inter, ← Finset.coe_inter, ← matroidFinsetRank_eq_card_iff,
    ← matroidFinsetRank_eq_card_iff, ← matroidFinsetRank_eq_card_iff]
  omega

private theorem map_sum_of_disjoint {α β γ : Type} (L : Matroid β) (R : Matroid γ)
    {f : β → α} {g : γ → α} (hf : Set.InjOn f L.E) (hg : Set.InjOn g R.E)
    (hmap : Disjoint (L.map f hf).E (R.map g hg).E) :
    ∃ h : Set.InjOn (Sum.elim f g) (L.sum R).E,
      (L.sum R).map (Sum.elim f g) h = (L.map f hf).disjointSum (R.map g hg) hmap := by
  have hd : Disjoint (f '' L.E) (g '' R.E) := hmap
  have h : Set.InjOn (Sum.elim f g) (L.sum R).E := by
    intro x hx y hy he
    cases x <;> cases y <;> simp only [Matroid.sum_ground, Set.mem_union, Set.mem_image,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, exists_false,
      or_false, false_or, exists_eq_right] at hx hy <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (hf hx hy he)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, hx, rfl⟩ ⟨_, hy, he.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, hy, rfl⟩ ⟨_, hx, he⟩)
    · exact congrArg Sum.inr (hg hx hy he)
  have hground : ((L.sum R).map (Sum.elim f g) h).E =
      ((L.map f hf).disjointSum (R.map g hg) hmap).E := by simp [Set.image_union, Set.image_image]
  refine ⟨h, Matroid.ext_indep hground (fun I hI => ?_)⟩
  simp only [Matroid.map_indep_iff, Matroid.disjointSum_indep_iff, Matroid.map_ground]
  have hIG : I ⊆ f '' L.E ∪ g '' R.E := by
    rw [hground] at hI
    simpa using hI
  constructor
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨hL, hR⟩ := (Matroid.sum_indep_iff L R).mp hJ
    rw [Set.image_sumElim] at hIG ⊢
    have hLsub := Set.image_mono hL.subset_ground (f := f)
    have hRsub := Set.image_mono hR.subset_ground (f := g)
    have hLE : (f '' (Sum.inl ⁻¹' J) ∪ g '' (Sum.inr ⁻¹' J)) ∩ (f '' L.E) =
        f '' (Sum.inl ⁻¹' J) := by
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr hLsub,
        (hd.symm.mono_left hRsub).inter_eq, Set.union_empty]
    have hRE : (f '' (Sum.inl ⁻¹' J) ∪ g '' (Sum.inr ⁻¹' J)) ∩ (g '' R.E) =
        g '' (Sum.inr ⁻¹' J) := by
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr hRsub,
        (hd.mono_left hLsub).inter_eq, Set.empty_union]
    exact ⟨⟨_, hL, hLE⟩, ⟨_, hR, hRE⟩, hIG⟩
  · rintro ⟨⟨A, hA, hIA⟩, ⟨B, hB, hIB⟩, _⟩
    refine ⟨Sum.inl '' A ∪ Sum.inr '' B, ?_, ?_⟩
    · simpa [Matroid.sum_indep_iff, Set.preimage_union, Set.preimage_image_eq _ Sum.inl_injective,
        Set.preimage_image_eq _ Sum.inr_injective] using And.intro hA hB
    · rw [Set.image_union, Set.image_image, Set.image_image]
      change I = f '' A ∪ g '' B
      rw [← hIA, ← hIB, ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hIG]

/-- A rank-additive partition is a direct sum of its restrictions. -/
theorem matroid_eq_disjointSum_of_rank_partition {α : Type} [Fintype α] (M : Matroid α)
    {X Y : Finset α} (hd : Disjoint X Y) (hu : X ∪ Y = M.E.toFinset)
    (hr : M.eRank.toNat = matroidFinsetRank M X + matroidFinsetRank M Y) :
    M = (M ↾ (X : Set α)).disjointSum (M ↾ (Y : Set α))
      (by simpa using Finset.disjoint_coe.mpr hd) := by
  have hU : (X : Set α) ∪ (Y : Set α) = M.E := by
    rw [← Finset.coe_union, hu, Set.coe_toFinset]
  refine Matroid.ext_indep (by simpa using hU.symm) fun I hI => ?_
  rw [Matroid.disjointSum_indep_iff]
  simpa [Matroid.restrict_indep_iff, hU, hI, Set.inter_subset_right] using
    indep_iff_inter_of_rank_partition M hd hu hr hI

/-- A partition is rank-additive exactly when each circuit lies on one side. -/
theorem matroid_rank_partition_iff_forall_circuit_subset {α : Type} [Fintype α] (M : Matroid α)
    {X Y : Finset α} (hd : Disjoint X Y) (hu : X ∪ Y = M.E.toFinset) :
    M.eRank.toNat = matroidFinsetRank M X + matroidFinsetRank M Y ↔
      ∀ C : Set α, M.IsCircuit C → C ⊆ (X : Set α) ∨ C ⊆ (Y : Set α) := by
  have hU : (X : Set α) ∪ (Y : Set α) = M.E := by
    rw [← Finset.coe_union, hu, Set.coe_toFinset]
  constructor
  · intro h C hC
    by_contra! hCross
    have hX : C ∩ (X : Set α) ⊂ C :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun he =>
        hCross.1 (he ▸ Set.inter_subset_right)⟩
    have hY : C ∩ (Y : Set α) ⊂ C :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun he =>
        hCross.2 (he ▸ Set.inter_subset_right)⟩
    exact hC.not_indep ((indep_iff_inter_of_rank_partition M hd hu h hC.subset_ground).mpr
      ⟨hC.ssubset_indep hX, hC.ssubset_indep hY⟩)
  · intro h
    have hXE : (X : Set α) ⊆ M.E := hU ▸ Set.subset_union_left
    have hYE : (Y : Set α) ⊆ M.E := hU ▸ Set.subset_union_right
    obtain ⟨I, hI⟩ := M.exists_isBasis (X : Set α) hXE
    obtain ⟨J, hJ⟩ := M.exists_isBasis (Y : Set α) hYE
    have hIJ : Disjoint I J := (Finset.disjoint_coe.mpr hd).mono hI.subset hJ.subset
    have hIndep : M.Indep (I ∪ J) := by
      by_contra hDep
      have hGround : I ∪ J ⊆ M.E := Set.union_subset hI.indep.subset_ground hJ.indep.subset_ground
      obtain ⟨C, hCsub, hC⟩ := (show M.Dep (I ∪ J) from ⟨hDep, hGround⟩).exists_isCircuit_subset
      have hLeft : (I ∪ J) ∩ (X : Set α) = I := by
        rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr hI.subset,
          ((Finset.disjoint_coe.mpr hd).symm.mono_left hJ.subset).inter_eq, Set.union_empty]
      have hRight : (I ∪ J) ∩ (Y : Set α) = J := by
        rw [Set.union_inter_distrib_right, ((Finset.disjoint_coe.mpr hd).mono_left hI.subset).inter_eq,
          Set.inter_eq_left.mpr hJ.subset, Set.empty_union]
      rcases h C hC with hCleft | hCright
      · exact hC.not_indep (hI.indep.subset (hLeft ▸ Set.subset_inter hCsub hCleft))
      · exact hC.not_indep (hJ.indep.subset (hRight ▸ Set.subset_inter hCsub hCright))
    have hLower := hIndep.encard_le_eRk_of_subset
      (Set.union_subset hI.indep.subset_ground hJ.indep.subset_ground)
    rw [Set.encard_union_eq hIJ, hI.encard_eq_eRk, hJ.encard_eq_eRk, Matroid.eRk_ground] at hLower
    have hUpper := M.eRk_union_le_eRk_add_eRk (X : Set α) (Y : Set α)
    rw [hU, Matroid.eRk_ground] at hUpper
    have hEq := congrArg ENat.toNat (hUpper.antisymm hLower)
    simpa only [matroidFinsetRank, ENat.toNat_add
      (M.isRkFinite_of_finite X.finite_toSet).eRk_lt_top.ne
      (M.isRkFinite_of_finite Y.finite_toSet).eRk_lt_top.ne] using hEq

private noncomputable def groundIsoMap {α β : Type} (M : Matroid α) (f : α → β) (hf : Set.InjOn f M.E) :
    MatroidGroundIso M (M.map f hf) := by
  have hb : Set.BijOn f M.E (M.map f hf).E := hf.bijOn_image
  let e : M.E ≃ (M.map f hf).E := hb.equiv f
  apply MatroidGroundIso.ofIndepEquiv M (M.map f hf) e
  intro I
  simp only [Matroid.restrictSubtype_indep_iff, Set.image_image]
  change M.Indep (Subtype.val '' I) ↔ (M.map f hf).Indep ((f ∘ Subtype.val) '' I)
  have hI : Subtype.val '' I ⊆ M.E := Set.image_subset_iff.mpr (fun x _ => x.2)
  simpa only [Set.image_image, Function.comp_def] using (Matroid.map_image_indep_iff (hf := hf) hI).symm

private theorem rank_partition_sets {α : Type} [Fintype α] (M : Matroid α)
    {X Y S : Set α} (hd : Disjoint X Y) (hS : S ⊆ X ∪ Y)
    (hr : (M.eRk (X ∪ Y)).toNat = (M.eRk X).toNat + (M.eRk Y).toNat) :
    (M.eRk S).toNat = (M.eRk (S ∩ X)).toNat + (M.eRk (S ∩ Y)).toNat := by
  let x := (Set.toFinite X).toFinset
  let y := (Set.toFinite Y).toFinset
  let s := (Set.toFinite S).toFinset
  have hx : (x : Set α) = X := Set.Finite.coe_toFinset _
  have hy : (y : Set α) = Y := Set.Finite.coe_toFinset _
  have hs : (s : Set α) = S := Set.Finite.coe_toFinset _
  have hd' : Disjoint x y := Finset.disjoint_coe.mp (by simpa only [hx, hy] using hd)
  have hS' : s ⊆ x ∪ y := Finset.coe_subset.mp (by simpa only [Finset.coe_union, hx, hy, hs] using hS)
  have hr' : matroidFinsetRank M (x ∪ y) = matroidFinsetRank M x + matroidFinsetRank M y := by
    simpa only [matroidFinsetRank, Finset.coe_union, hx, hy] using hr
  simpa only [matroidFinsetRank, Finset.coe_inter, hx, hy, hs] using
    matroidFinsetRank_partition M hd' hS' hr'

private theorem rank_separator_of_restrict {α : Type} [Fintype α] (M : Matroid α)
    {X Y S : Set α} (hd : Disjoint X Y) (hu : X ∪ Y = M.E)
    (hr : M.eRank.toNat = (M.eRk X).toNat + (M.eRk Y).toNat) (hS : S ⊆ X)
    (h : ((M ↾ X).eRk S).toNat + ((M ↾ X).eRk (X \ S)).toNat = (M ↾ X).eRank.toNat) :
    (M.eRk S).toNat + (M.eRk (M.E \ S)).toNat = M.eRank.toNat := by
  have hp := rank_partition_sets M hd (S := M.E \ S) (by rw [hu]; exact Set.sdiff_subset)
    (by rw [hu, Matroid.eRk_ground, hr])
  have hX : (M.E \ S) ∩ X = X \ S := by rw [← hu]; ext i; simp; tauto
  have hY : (M.E \ S) ∩ Y = Y := by
    apply Set.inter_eq_right.mpr
    exact fun i hi => ⟨hu ▸ Or.inr hi, fun his => Set.disjoint_left.mp hd (hS his) hi⟩
  rw [hX, hY] at hp
  rw [Matroid.restrict_eRk_eq M hS, Matroid.restrict_eRk_eq M Set.sdiff_subset,
    Matroid.eRank_restrict] at h
  omega

private theorem exists_connected_sum_map {α : Type} [Fintype α] (M : Matroid α) :
    ∃ (D : MatroidDirectSum.{0}) (f : D.groundType → α) (hf : Set.InjOn f D.matroid.E),
      D.matroid.map f hf = M ∧
      ∀ K ∈ D.components, MatroidRankConnected K.matroid ∧ K.matroid.E.Nonempty ∧
        ∃ X : Set α, X ⊆ M.E ∧ (M.eRk X).toNat + (M.eRk (M.E \ X)).toNat = M.eRank.toNat ∧
          Nonempty (MatroidGroundIso (M ↾ X) K.matroid) := by
  generalize he : M.E.toFinset.card = n
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hne : M.E.Nonempty
    · by_cases hc : MatroidRankConnected M
      · let K : FiniteMatroidComponent := { groundType := α, matroid := M }
        refine ⟨.component K, id, Set.injOn_id _, ?_, ?_⟩
        · exact Matroid.map_id
        · intro J hJ
          have hJK : J = K := Multiset.mem_singleton.mp hJ
          subst J
          exact ⟨hc, hne, M.E, Set.Subset.rfl, by simp, ⟨by simpa using MatroidGroundIso.refl M⟩⟩
      · unfold MatroidRankConnected at hc
        push Not at hc
        obtain ⟨X, Y, hd, hu, hx, hy, hr⟩ := hc
        have hxy : matroidFinsetRank M X + matroidFinsetRank M Y = M.eRank.toNat := by
          have hp := M.eRk_union_le_eRk_add_eRk (X : Set α) (Y : Set α)
          rw [← Finset.coe_union, ← matroidFinsetRank_natCast, ← matroidFinsetRank_natCast,
            ← matroidFinsetRank_natCast, ← ENat.natCast_add] at hp
          have hp : matroidFinsetRank M (X ∪ Y) ≤ matroidFinsetRank M X + matroidFinsetRank M Y :=
            ENat.natCast_le_natCast.mp hp
          rw [hu, matroidFinsetRank_ground] at hp
          omega
        have hn : X.card + Y.card = n := by rwa [← Finset.card_union_of_disjoint hd, hu]
        have hcard (T : Set α) (F : Finset α) (hT : T = ↑F) : T.toFinset.card = F.card := by
          congr 1
          exact Finset.coe_injective ((Set.coe_toFinset T).trans hT)
        have hxcard := hcard (M ↾ (X : Set α)).E X rfl
        have hycard := hcard (M ↾ (Y : Set α)).E Y rfl
        obtain ⟨D, f, hf, heD, hD⟩ := ih X.card (by have := hy.card_pos; omega) _ hxcard
        obtain ⟨E, g, hg, heE, hE⟩ := ih Y.card (by have := hx.card_pos; omega) _ hycard
        have hd' : Disjoint (D.matroid.map f hf).E (E.matroid.map g hg).E := by
          rw [heD, heE]
          simpa using Finset.disjoint_coe.mpr hd
        obtain ⟨hi, hsum⟩ := map_sum_of_disjoint D.matroid E.matroid hf hg hd'
        refine ⟨D.sum E, Sum.elim f g, hi, ?_, ?_⟩
        · change (D.matroid.sum E.matroid).map (Sum.elim f g) hi = M
          rw [hsum]
          have h := matroid_eq_disjointSum_of_rank_partition M hd hu hxy.symm
          simpa only [heD, heE] using h.symm
        · intro K hK
          change K ∈ D.components + E.components at hK
          have hX : (X : Set α) ⊆ M.E := by
            intro x hx
            rw [← Set.coe_toFinset M.E, ← hu]
            exact Finset.mem_union_left _ hx
          have hY : (Y : Set α) ⊆ M.E := by
            intro x hy
            rw [← Set.coe_toFinset M.E, ← hu]
            exact Finset.mem_union_right _ hy
          have hU : (X : Set α) ∪ (Y : Set α) = M.E := by
            rw [← Finset.coe_union, hu, Set.coe_toFinset]
          have hdXY : Disjoint (X : Set α) (Y : Set α) := Finset.disjoint_coe.mpr hd
          rcases Multiset.mem_add.mp hK with hK | hK
          · obtain ⟨hc, hne, S, hS, hsep, hIso⟩ := hD K hK
            have hS' : S ⊆ (X : Set α) := hS
            rw [Matroid.restrict_restrict_eq M hS'] at hIso
            exact ⟨hc, hne, S, hS'.trans hX,
              rank_separator_of_restrict M hdXY hU hxy.symm hS' hsep, hIso⟩
          · obtain ⟨hc, hne, S, hS, hsep, hIso⟩ := hE K hK
            have hS' : S ⊆ (Y : Set α) := hS
            rw [Matroid.restrict_restrict_eq M hS'] at hIso
            exact ⟨hc, hne, S, hS'.trans hY,
              rank_separator_of_restrict M hdXY.symm (by rw [Set.union_comm]; exact hU)
                (by rw [← Nat.add_comm]; exact hxy.symm) hS' hsep, hIso⟩
    · have hEmpty : M.E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      let D : MatroidDirectSum.{0} := .empty
      let f : D.groundType → α := PEmpty.elim
      have hf : Set.InjOn f D.matroid.E := fun x => x.elim
      refine ⟨D, f, hf, ?_, by simp [D, MatroidDirectSum.components]⟩
      have hc : (D.matroid.map f hf).E = ∅ := by
        rw [Matroid.map_ground]
        exact Set.image_empty _
      apply Matroid.ext_indep (hc.trans hEmpty.symm)
      intro I hI
      have hI0 : I = ∅ := Set.subset_empty_iff.mp (hc ▸ hI)
      simp [hI0]

/-- Every finite matroid is a direct sum of nonempty rank-connected restrictions,
with the presentation identified on the actual matroid ground. Each component
comes from a rank-additive partition with its complement. -/
theorem matroid_exists_connectedDirectSum {α : Type} [Fintype α] (M : Matroid α) :
    ∃ D : MatroidDirectSum.{0}, Nonempty (MatroidGroundIso M D.matroid) ∧
      ∀ K ∈ D.components, MatroidRankConnected K.matroid ∧ K.matroid.E.Nonempty ∧
        ∃ X : Set α, X ⊆ M.E ∧ (M.eRk X).toNat + (M.eRk (M.E \ X)).toNat = M.eRank.toNat ∧
          Nonempty (MatroidGroundIso (M ↾ X) K.matroid) := by
  obtain ⟨D, f, hf, h, hD⟩ := exists_connected_sum_map M
  exact ⟨D, ⟨h ▸ (groundIsoMap D.matroid f hf).symm⟩, hD⟩

/-- Tutte sufficiency from a class condition on the intrinsic connected components. -/
theorem matroid_invariants_eq_of_rankComponents_tutte_eq {α β : Type} [Fintype α] [Fintype β]
    (C : TutteComponentClass) (M : Matroid α) (N : Matroid β)
    (hM : ∀ (X : Set α) (K : FiniteMatroidComponent.{0}), X ⊆ M.E →
      (M.eRk X).toNat + (M.eRk (M.E \ X)).toNat = M.eRank.toNat →
      MatroidRankConnected K.matroid → K.matroid.E.Nonempty → MatroidGroundIso (M ↾ X) K.matroid →
      C.Holds K)
    (hN : ∀ (Y : Set β) (K : FiniteMatroidComponent.{0}), Y ⊆ N.E →
      (N.eRk Y).toNat + (N.eRk (N.E \ Y)).toNat = N.eRank.toNat →
      MatroidRankConnected K.matroid → K.matroid.E.Nonempty → MatroidGroundIso (N ↾ Y) K.matroid →
      C.Holds K)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  obtain ⟨D, ⟨i⟩, hD⟩ := matroid_exists_connectedDirectSum M
  obtain ⟨E, ⟨j⟩, hE⟩ := matroid_exists_connectedDirectSum N
  apply matroid_invariants_eq_of_connected_component_tutte_eq C D E i j _ _ hT
  · intro K hK
    obtain ⟨hc, hne, X, hX, hsep, ⟨hI⟩⟩ := hD K hK
    exact ⟨hc, hne, hM X K hX hsep hc hne hI⟩
  · intro K hK
    obtain ⟨hc, hne, Y, hY, hsep, ⟨hI⟩⟩ := hE K hK
    exact ⟨hc, hne, hN Y K hY hsep hc hne hI⟩

end DaisyRips
