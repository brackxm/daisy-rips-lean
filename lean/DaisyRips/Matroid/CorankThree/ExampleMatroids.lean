/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FlatCompression
import Mathlib.Combinatorics.Matroid.Sum

/-!
# Geometric examples in the corank-three comparison

The two simple dual geometries are built from finite basis tables. Rank-one
and rank-two flats are computed as closures of bases of the corresponding
rank.
-/

open Finset Set
open scoped Matroid

namespace DaisyRips

private structure BasisTable (α : Type*) [DecidableEq α] where
  bases : Finset (Finset α)
  nonempty : bases.Nonempty
  exchange : ∀ X ∈ bases, ∀ Y ∈ bases, ∀ a ∈ X \ Y,
    ∃ b ∈ Y \ X, insert b (X.erase a) ∈ bases

noncomputable section

open scoped Classical

private theorem toFinite_toFinset_coe {α : Type*} (S : Finset α) :
    (Set.toFinite (S : Set α)).toFinset = S :=
  Finset.coe_injective (Set.Finite.coe_toFinset _)

private def BasisTable.matroid {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α) :
    Matroid α :=
  Matroid.ofIsBaseOfFinite Set.finite_univ (fun S => (Set.toFinite S).toFinset ∈ T.bases)
    (by
      obtain ⟨B, hB⟩ := T.nonempty
      exact ⟨(B : Set α), by rwa [toFinite_toFinset_coe]⟩)
    (by
      intro X Y hX hY a ha
      obtain ⟨b, hb, hB⟩ := T.exchange _ hX _ hY a (by
        simpa only [Finset.mem_sdiff, Set.mem_sdiff, Set.Finite.mem_toFinset] using ha)
      have hEq : (Set.toFinite (insert b (X \ {a}))).toFinset =
          insert b ((Set.toFinite X).toFinset.erase a) := by
        apply Finset.coe_injective
        ext x
        simp
      refine ⟨b, by simpa only [Finset.mem_sdiff, Set.mem_sdiff, Set.Finite.mem_toFinset] using hb, ?_⟩
      change (Set.toFinite (insert b (X \ {a}))).toFinset ∈ T.bases
      rwa [hEq])
    (fun _ _ => Set.subset_univ _)

private theorem BasisTable.ground {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α) :
    T.matroid.E = Set.univ :=
  rfl

private theorem BasisTable.isBase_iff {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α)
    (S : Finset α) : T.matroid.IsBase (S : Set α) ↔ S ∈ T.bases := by
  change (Set.toFinite (S : Set α)).toFinset ∈ T.bases ↔ _
  rw [toFinite_toFinset_coe]

private theorem BasisTable.eRank_of_mem {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α)
    {B : Finset α} (hB : B ∈ T.bases) : T.matroid.eRank = (B.card : ℕ∞) :=
  (((T.isBase_iff B).mpr hB).encard_eq_eRank).symm.trans (Set.encard_coe_eq_coe_finsetCard _)

private def tableRank {α : Type*} [DecidableEq α] (B : Finset (Finset α)) (S : Finset α) : ℕ :=
  B.sup fun X => (X ∩ S).card

private theorem BasisTable.finsetRank {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α)
    (S : Finset α) : matroidFinsetRank T.matroid S = tableRank T.bases S := by
  let M := T.matroid
  have hS : (S : Set α) ⊆ M.E := by rw [T.ground]; exact Set.subset_univ _
  unfold tableRank
  apply le_antisymm
  · obtain ⟨I, hI⟩ := M.exists_isBasis (S : Set α) hS
    obtain ⟨D, hD, hDI⟩ := hI.exists_isBasis_inter_eq_of_superset hS Set.Subset.rfl
    let B := (Set.toFinite D).toFinset
    have hB : B ∈ T.bases := (T.isBase_iff B).mp (by
      rw [Set.Finite.coe_toFinset]
      exact Matroid.isBasis_ground_iff.mp hD)
    have hc : (B ∩ S).card = matroidFinsetRank M S := by
      change (B ∩ S).card = (M.eRk (S : Set α)).toNat
      rw [← Set.ncard_coe_finset, Finset.coe_inter, Set.Finite.coe_toFinset, hDI]
      exact congrArg ENat.toNat hI.encard_eq_eRk
    rw [← hc]
    exact Finset.le_sup (f := fun X : Finset α => (X ∩ S).card) hB
  · apply Finset.sup_le
    intro B hB
    have hi := ((T.isBase_iff B).mpr hB).indep.subset (Set.inter_subset_left :
      (B : Set α) ∩ (S : Set α) ⊆ (B : Set α))
    have hr := hi.encard_le_eRk_of_subset Set.inter_subset_right
    rw [← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard, ← matroidFinsetRank_natCast M S] at hr
    exact_mod_cast hr

private def tableClosure {α : Type*} [Fintype α] [DecidableEq α] (B : Finset (Finset α)) (S : Finset α) :
    Finset α :=
  Finset.univ.filter fun e => tableRank B (insert e S) = tableRank B S

private theorem BasisTable.closureFinset {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α)
    (S : Finset α) : matroidClosureFinset T.matroid S = tableClosure T.bases S := by
  let M := T.matroid
  ext e
  simp only [matroidClosureFinset, Set.mem_toFinset, tableClosure, Finset.mem_filter,
    Finset.mem_univ, true_and, ← T.finsetRank, matroidFinsetRank, Finset.coe_insert]
  change e ∈ M.closure (S : Set α) ↔ (M.eRk (insert e (S : Set α))).toNat = (M.eRk (S : Set α)).toNat
  have hf : M.eRk (S : Set α) ≠ ⊤ := (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne
  constructor
  · intro he
    rw [← M.eRk_insert_closure_eq, Set.insert_eq_of_mem he, M.eRk_closure_eq]
  · intro h
    by_contra hn
    have he : e ∈ M.E := by rw [T.ground]; exact Set.mem_univ _
    rw [M.eRk_insert_eq_add_one ⟨he, hn⟩, ENat.toNat_add hf (by simp)] at h
    simp at h

private def tableRankFlats {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset (Finset α)) (r : ℕ) : Finset (Finset α) :=
  (((Finset.univ : Finset α).powersetCard r).filter fun S => tableRank B S = r).image (tableClosure B)

private theorem BasisTable.rankFlats {α : Type*} [Fintype α] [DecidableEq α] (T : BasisTable α)
    (r : ℕ) : matroidRankFlatFinsets T.matroid r = tableRankFlats T.bases r := by
  let M := T.matroid
  ext H
  rw [mem_matroidRankFlatFinsets, tableRankFlats, Finset.mem_image]
  constructor
  · rintro ⟨hF, hRank⟩
    obtain ⟨I, hI⟩ := M.exists_isBasis (H : Set α) hF.subset_ground
    let S := (Set.toFinite I).toFinset
    have hcard : S.card = r := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact (congrArg ENat.toNat hI.encard_eq_eRk).trans hRank
    have hR : matroidFinsetRank M S = r := by
      rw [← hcard]
      apply (matroidFinsetRank_eq_card_iff M S).mpr
      rw [Set.Finite.coe_toFinset]
      exact hI.indep
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      (T.finsetRank S).symm.trans hR⟩, ?_⟩
    rw [← T.closureFinset]
    apply Finset.coe_injective
    rw [matroidClosureFinset, Set.coe_toFinset, Set.Finite.coe_toFinset, hI.closure_eq_closure, hF.closure]
  · rintro ⟨S, hs, rfl⟩
    rw [← T.closureFinset]
    exact ⟨matroidClosureFinset_isFlat M S,
      (matroidClosureFinset_rank M S).trans ((T.finsetRank S).trans (Finset.mem_filter.mp hs).2)⟩

private theorem BasisTable.loopless_of_singletonRank {α : Type*} [Fintype α] [DecidableEq α]
    (T : BasisTable α) (h : ∀ a : α, tableRank T.bases {a} = 1) : T.matroid.Loopless := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun a ha => ?_⟩
  have hG : ({a} : Finset α) ⊆ T.matroid.E.toFinset := by rw [T.ground]; simp
  have hh : matroidFinsetRank T.matroid {a} = 0 :=
    (matroidFinsetRank_eq_zero_iff_subset_loops T.matroid {a} hG).mpr (by simpa using ha)
  rw [T.finsetRank, h a] at hh
  exact Nat.one_ne_zero hh

/-- Selected lines with no repeated pair and a noncollinear triple define a
rank-three matroid. An unclaimed pair is its own line. -/
theorem rankThreeMatroid_realizes_lines {α : Type*} [Fintype α] (lines : Finset (Finset α))
    (hunique : ∀ P : Finset α, P.card = 2 → ∀ H ∈ lines, ∀ K ∈ lines,
      P ⊆ H → P ⊆ K → H = K)
    (htriple : ∃ B : Finset α, B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H) :
    ∃ M : Matroid α, M.E = Set.univ ∧ M.eRank = 3 ∧
      (∀ B : Finset α, M.IsBase (B : Set α) ↔ B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H) ∧
      (∀ P : Finset α, P.card = 2 → M.Indep (P : Set α) ∧
        (∀ H ∈ lines, P ⊆ H → matroidClosureFinset M P = H) ∧
        ((∀ H ∈ lines, ¬ P ⊆ H) → matroidClosureFinset M P = P)) := by
  let bases := (Finset.univ.powersetCard 3).filter fun B : Finset α => ∀ H ∈ lines, ¬ B ⊆ H
  have hb (B : Finset α) : B ∈ bases ↔ B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H := by simp [bases]
  obtain ⟨B₀, hB₀⟩ := htriple
  let T : BasisTable α := ⟨bases, ⟨B₀, (hb _).mpr hB₀⟩, by
    intro X hX Y hY x hx
    rw [hb] at hX hY
    obtain ⟨hxX, hxY⟩ := Finset.mem_sdiff.mp hx
    let P := X.erase x
    have hP : P.card = 2 := by dsimp [P]; rw [Finset.card_erase_of_mem hxX, hX.1]
    have hPX : P ⊆ X := Finset.erase_subset _ _
    have hdiff : (Y \ X).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      have hYX : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp he
      have heq := Finset.eq_of_subset_of_card_le hYX (by rw [hX.1, hY.1])
      exact hxY (heq ▸ hxX)
    by_contra h
    have hline (y) (hy : y ∈ Y \ X) : ∃ H ∈ lines, insert y P ⊆ H := by
      by_contra hh
      push Not at hh
      have hyP : y ∉ P := fun hyP => (Finset.mem_sdiff.mp hy).2 (hPX hyP)
      exact h ⟨y, hy, (hb _).mpr ⟨by rw [Finset.card_insert_of_notMem hyP, hP], hh⟩⟩
    obtain ⟨y, hy⟩ := hdiff
    obtain ⟨H, hH, hyH⟩ := hline y hy
    have hPH : P ⊆ H := (Finset.subset_insert _ _).trans hyH
    apply hY.2 H hH
    intro z hzY
    by_cases hzX : z ∈ X
    · exact hPH (Finset.mem_erase.mpr ⟨fun he => hxY (he ▸ hzY), hzX⟩)
    · obtain ⟨K, hK, hzK⟩ := hline z (Finset.mem_sdiff.mpr ⟨hzY, hzX⟩)
      have he := hunique P hP H hH K hK hPH ((Finset.subset_insert _ _).trans hzK)
      exact he ▸ hzK (Finset.mem_insert_self _ _)⟩
  have hRank : T.matroid.eRank = 3 := by
    rw [T.eRank_of_mem ((hb _).mpr hB₀), hB₀.1]
    rfl
  refine ⟨T.matroid, T.ground, hRank, fun B => (T.isBase_iff B).trans (hb B), ?_⟩
  intro P hP
  have hbase (z : α) (hz : z ∉ P) (h : ∀ H ∈ lines, ¬ insert z P ⊆ H) :
      T.matroid.IsBase (↑(insert z P) : Set α) :=
    (T.isBase_iff _).mpr ((hb _).mpr ⟨by rw [Finset.card_insert_of_notMem hz, hP], h⟩)
  have hex : ∃ z, z ∉ P ∧ ∀ H ∈ lines, ¬ insert z P ⊆ H := by
    by_cases h : ∃ H ∈ lines, P ⊆ H
    · obtain ⟨H, hH, hPH⟩ := h
      obtain ⟨z, _, hz⟩ := Finset.not_subset.mp (hB₀.2 H hH)
      refine ⟨z, fun hzP => hz (hPH hzP), fun K hK hzK => ?_⟩
      have he := hunique P hP H hH K hK hPH ((Finset.subset_insert _ _).trans hzK)
      exact hz (he ▸ hzK (Finset.mem_insert_self _ _))
    · push Not at h
      have hnp : ¬ B₀ ⊆ P := fun hs => by have := Finset.card_le_card hs; omega
      obtain ⟨z, _, hz⟩ := Finset.not_subset.mp hnp
      exact ⟨z, hz, fun K hK hzK => h K hK ((Finset.subset_insert _ _).trans hzK)⟩
  obtain ⟨z, hz, hzline⟩ := hex
  have hi : T.matroid.Indep (P : Set α) :=
    (hbase z hz hzline).indep.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  have hm (x : α) (hx : x ∉ P) : x ∉ T.matroid.closure (P : Set α) ↔
      ∀ H ∈ lines, ¬ insert x P ⊆ H := by
    rw [hi.notMem_closure_iff_of_notMem hx (by simp [T.ground])]
    constructor
    · intro hind H hH hsub
      have hind' : T.matroid.Indep (↑(insert x P) : Set α) := by
        simpa only [Finset.coe_insert] using hind
      have hc : (insert x P).card = 3 := by rw [Finset.card_insert_of_notMem hx, hP]
      have hr : T.matroid.eRank ≤ T.matroid.eRk (↑(insert x P) : Set α) := by
        rw [hind'.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hc, hRank]
        exact le_rfl
      have hB := hind'.isBase_of_eRk_ge (Set.toFinite _) hr
      exact ((hb _).mp ((T.isBase_iff _).mp hB)).2 H hH hsub
    · exact fun h => by simpa only [Finset.coe_insert] using (hbase x hx h).indep
  refine ⟨hi, ?_, ?_⟩
  · intro H hH hPH
    ext x
    simp only [matroidClosureFinset, Set.mem_toFinset]
    by_cases hx : x ∈ P
    · exact iff_of_true (T.matroid.subset_closure _ (by rw [T.ground]; exact Set.subset_univ _) hx) (hPH hx)
    · rw [← not_iff_not, hm x hx]
      constructor
      · exact fun h hxH => h H hH (Finset.insert_subset_iff.mpr ⟨hxH, hPH⟩)
      · intro hxH K hK hsub
        have he := hunique P hP H hH K hK hPH ((Finset.subset_insert _ _).trans hsub)
        exact hxH (he ▸ hsub (Finset.mem_insert_self _ _))
  · intro h
    ext x
    simp only [matroidClosureFinset, Set.mem_toFinset]
    by_cases hx : x ∈ P
    · exact iff_of_true (T.matroid.subset_closure _ (by rw [T.ground]; exact Set.subset_univ _) hx) hx
    · exact iff_of_false ((hm x hx).mpr (fun H hH hsub =>
        h H hH ((Finset.subset_insert _ _).trans hsub))) hx

private theorem mem_closure_iff_eRk_insert_eq_of_ground_univ {α : Type*} [Fintype α]
    (M : Matroid α) (hM : M.E = Set.univ) (X : Set α) (x : α) :
    x ∈ M.closure X ↔ M.eRk (insert x X) = M.eRk X := by
  constructor
  · intro hx
    rw [← M.eRk_insert_closure_eq, Set.insert_eq_of_mem hx, M.eRk_closure_eq]
  · intro hr
    have hcl := (M.isRkFinite_of_finite (Set.toFinite X)).closure_eq_closure_of_subset_of_eRk_ge_eRk
      (Set.subset_insert x X) hr.le
    rw [hcl]
    exact M.subset_closure _ (hM ▸ Set.subset_univ _) (Set.mem_insert _ _)

/-- Positive point weights are realized by parallel copies, with a disjoint
set of loops. The rank-two flats are exactly the unions of all the loops
with all copies of the points on a selected line or on an unclaimed pair. -/
theorem rankThreeMatroid_realizes_weighted_line_flats {α : Type*} [Fintype α]
    (lines : Finset (Finset α)) (a : α → ℕ) (ell : ℕ) (ha : ∀ i, 0 < a i)
    (hunique : ∀ P : Finset α, P.card = 2 → ∀ H ∈ lines, ∀ K ∈ lines,
      P ⊆ H → P ⊆ K → H = K)
    (htriple : ∃ B : Finset α, B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H) :
    ∃ W : Matroid ((Σ i, Fin (a i)) ⊕ Fin ell), W.E = Set.univ ∧ W.eRank = 3 ∧
      (∀ B : Set ((Σ i, Fin (a i)) ⊕ Fin ell),
        let I := Sum.inl ⁻¹' B
        let P : Set α := Sigma.fst '' I
        W.IsBase B ↔ Sum.inr ⁻¹' B = ∅ ∧ Set.InjOn Sigma.fst I ∧ P.encard = 3 ∧
          ∀ H ∈ lines, ¬ P ⊆ (H : Set α)) ∧
      (∀ F : Set ((Σ i, Fin (a i)) ⊕ Fin ell), W.IsFlat F ∧ W.eRk F = 2 ↔
        ∃ H : Finset α,
          ((H ∈ lines ∧ 2 ≤ H.card) ∨ (H.card = 2 ∧ ∀ K ∈ lines, ¬ H ⊆ K)) ∧
          F = Sum.inl '' (Sigma.fst ⁻¹' (H : Set α)) ∪ Set.range Sum.inr) := by
  obtain ⟨M, hM, hr, hBase, hPair⟩ := rankThreeMatroid_realizes_lines lines hunique htriple
  let f : (Σ i, Fin (a i)) → α := Sigma.fst
  let W := (M.comap f).sum (Matroid.loopyOn (Set.univ : Set (Fin ell)))
  have hsurj : Function.Surjective f := fun i => ⟨⟨i, ⟨0, ha i⟩⟩, rfl⟩
  have hW : W.E = Set.univ := by
    simp [W, hM, Set.image_univ, Set.range_inl_union_range_inr]
  have hb (B : Set ((Σ i, Fin (a i)) ⊕ Fin ell)) :
      W.IsBase B ↔ Sum.inr ⁻¹' B = ∅ ∧ Set.InjOn f (Sum.inl ⁻¹' B) ∧
        M.IsBase (f '' (Sum.inl ⁻¹' B)) := by
    rw [Matroid.sum_isBase_iff, Matroid.loopyOn_isBase_iff, Matroid.comap_isBase_iff,
      hsurj.image_preimage, Matroid.isBasis_ground_iff, hM, Set.preimage_univ]
    simp only [Set.subset_univ, true_and, and_comm]
  let support (X : Set ((Σ i, Fin (a i)) ⊕ Fin ell)) : Set α := f '' (Sum.inl ⁻¹' X)
  let lift (Y : Set α) : Set ((Σ i, Fin (a i)) ⊕ Fin ell) :=
    Sum.inl '' (f ⁻¹' Y) ∪ Set.range Sum.inr
  have hRank (X : Set ((Σ i, Fin (a i)) ⊕ Fin ell)) : W.eRk X = M.eRk (support X) := by
    obtain ⟨I, hI⟩ := W.exists_isBasis X (by rw [hW]; exact Set.subset_univ _)
    obtain ⟨hBasis, hRight⟩ := Matroid.sum_isBasis_iff.mp hI
    have hEmpty := (Matroid.loopyOn_isBasis_iff.mp hRight).1
    have hLeft : Sum.inl '' (Sum.inl ⁻¹' I) = I := by
      simpa only [hEmpty, Set.image_empty, Set.union_empty] using
        Set.image_preimage_inl_union_image_preimage_inr I
    rw [hI.eRk_eq_encard, ← hLeft, Sum.inl_injective.encard_image,
      ← hBasis.eRk_eq_encard, Matroid.eRk_comap]
  have hSupportLift (Y : Set α) : support (lift Y) = Y := by
    simp [support, lift, Set.preimage_image_eq _ Sum.inl_injective, hsurj.image_preimage]
  have hClosure (X : Set ((Σ i, Fin (a i)) ⊕ Fin ell)) :
      W.closure X = lift (M.closure (support X)) := by
    ext (x | x)
    · have hInsert : support (insert (Sum.inl x) X) = insert (f x) (support X) := by
        have he : Sum.inl ⁻¹' insert (Sum.inl x) X = insert x (Sum.inl ⁻¹' X) := by
          ext y
          simp
        simp only [support, he, Set.image_insert_eq]
      rw [mem_closure_iff_eRk_insert_eq_of_ground_univ W hW, hRank, hRank, hInsert,
        ← mem_closure_iff_eRk_insert_eq_of_ground_univ M hM]
      simp [lift]
    · have hInsert : support (insert (Sum.inr x) X) = support X := by
        have he : Sum.inl ⁻¹' insert (Sum.inr x) X = Sum.inl ⁻¹' X := by
          ext y
          simp
        simp only [support, he]
      rw [mem_closure_iff_eRk_insert_eq_of_ground_univ W hW, hRank, hRank, hInsert]
      simp [lift]
  have hWrank : W.eRank = 3 := by
    have hSupportGround : support W.E = M.E := by simp [hW, hM, support, hsurj.range_eq]
    rw [← Matroid.eRk_ground W, hRank, hSupportGround, Matroid.eRk_ground, hr]
  refine ⟨W, hW, hWrank, ?_, ?_⟩
  · intro B
    rw [hb]
    apply and_congr_right (fun _ => and_congr_right (fun _ => ?_))
    let P := support B
    let Q := (Set.toFinite P).toFinset
    have hQ : (Q : Set α) = P := Set.Finite.coe_toFinset _
    change M.IsBase P ↔ P.encard = 3 ∧ ∀ H ∈ lines, ¬ P ⊆ (H : Set α)
    rw [← hQ, Set.encard_coe_eq_coe_finsetCard, hBase]
    norm_cast
  · intro F
    change W.IsFlat F ∧ W.eRk F = 2 ↔ ∃ H : Finset α,
      ((H ∈ lines ∧ 2 ≤ H.card) ∨ (H.card = 2 ∧ ∀ K ∈ lines, ¬ H ⊆ K)) ∧ F = lift (H : Set α)
    constructor
    · rintro ⟨hFlat, hTwo⟩
      rw [hRank] at hTwo
      obtain ⟨I, hI⟩ := M.exists_isBasis (support F) (by rw [hM]; exact Set.subset_univ _)
      let P := (Set.toFinite I).toFinset
      have hP : (P : Set α) = I := Set.Finite.coe_toFinset _
      have hCard : P.card = 2 := by
        exact_mod_cast (Set.encard_coe_eq_coe_finsetCard P).symm.trans
          (hP ▸ hI.encard_eq_eRk.trans hTwo)
      have hLift : F = lift (matroidClosureFinset M P : Set α) := by
        rw [← hFlat.closure, hClosure, matroidClosureFinset, Set.coe_toFinset, hP,
          hI.closure_eq_closure]
      by_cases h : ∃ H ∈ lines, P ⊆ H
      · obtain ⟨H, hH, hPH⟩ := h
        rw [(hPair P hCard).2.1 H hH hPH] at hLift
        exact ⟨H, Or.inl ⟨hH, hCard ▸ Finset.card_le_card hPH⟩, hLift⟩
      · push Not at h
        rw [(hPair P hCard).2.2 h] at hLift
        exact ⟨P, Or.inr ⟨hCard, h⟩, hLift⟩
    · rintro ⟨H, hH, rfl⟩
      have hC : ∃ P : Finset α, P.card = 2 ∧ matroidClosureFinset M P = H := by
        rcases hH with ⟨hH, hSize⟩ | ⟨hCard, hUnclaimed⟩
        · obtain ⟨P, hPH, hCard⟩ := Finset.exists_subset_card_eq hSize
          exact ⟨P, hCard, (hPair P hCard).2.1 H hH hPH⟩
        · exact ⟨H, hCard, (hPair H hCard).2.2 hUnclaimed⟩
      obtain ⟨P, hCard, rfl⟩ := hC
      rw [hRank, hSupportLift, matroidClosureFinset, Set.coe_toFinset, Matroid.eRk_closure_eq,
        (hPair P hCard).1.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hCard]
      refine ⟨Matroid.isFlat_iff_closure_eq.mpr ?_, rfl⟩
      rw [hClosure, hSupportLift, Matroid.closure_closure]

/-- Positive point weights are realized by parallel copies, with a disjoint
set of loops. A basis picks distinct points forming a noncollinear triple. -/
theorem rankThreeMatroid_realizes_weighted_lines {α : Type*} [Fintype α]
    (lines : Finset (Finset α)) (a : α → ℕ) (ell : ℕ) (ha : ∀ i, 0 < a i)
    (hunique : ∀ P : Finset α, P.card = 2 → ∀ H ∈ lines, ∀ K ∈ lines,
      P ⊆ H → P ⊆ K → H = K)
    (htriple : ∃ B : Finset α, B.card = 3 ∧ ∀ H ∈ lines, ¬ B ⊆ H) :
    ∃ W : Matroid ((Σ i, Fin (a i)) ⊕ Fin ell), W.E = Set.univ ∧ W.eRank = 3 ∧
      ∀ B : Set ((Σ i, Fin (a i)) ⊕ Fin ell),
        let I := Sum.inl ⁻¹' B
        let P : Set α := Sigma.fst '' I
        W.IsBase B ↔ Sum.inr ⁻¹' B = ∅ ∧ Set.InjOn Sigma.fst I ∧ P.encard = 3 ∧
          ∀ H ∈ lines, ¬ P ⊆ (H : Set α) := by
  obtain ⟨W, hW, hr, hBasis, _⟩ :=
    rankThreeMatroid_realizes_weighted_line_flats lines a ell ha hunique htriple
  exact ⟨W, hW, hr, hBasis⟩

end

/-- The seven three-element Fano lines. -/
def matroidFanoLines : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

private def fanoBases : Finset (Finset (Fin 7)) :=
  (Finset.univ : Finset (Fin 7)).powersetCard 3 \ matroidFanoLines

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fanoBases_exchange :
    ∀ X ∈ fanoBases, ∀ Y ∈ fanoBases, ∀ a ∈ X \ Y,
      ∃ b ∈ Y \ X, insert b (X.erase a) ∈ fanoBases := by
  decide +kernel

private def fanoTable : BasisTable (Fin 7) :=
  ⟨fanoBases, ⟨{0, 1, 3}, by decide⟩, fanoBases_exchange⟩

/-- The Fano matroid, with its seven lines indexed by the nonzero binary
vectors in order of their binary values. -/
noncomputable def matroidFano : Matroid (Fin 7) :=
  fanoTable.matroid

/-- The eight-point line of the cap-24 simple dual. -/
def matroidCapTwentyFourLongLine : Finset (Fin 10) :=
  (Finset.univ : Finset (Fin 10)).filter fun i => i.val < 8

/-- The complete line set of the cap-24 simple dual. -/
def matroidCapTwentyFourSimpleLines : Finset (Finset (Fin 10)) :=
  insert matroidCapTwentyFourLongLine (((Finset.univ : Finset (Fin 10)).powersetCard 2).filter
    fun S => ¬ S ⊆ matroidCapTwentyFourLongLine)

private def capTwentyFourBases : Finset (Finset (Fin 10)) :=
  ((Finset.univ : Finset (Fin 10)).powersetCard 3).filter fun S => ¬ S ⊆ matroidCapTwentyFourLongLine

private theorem capTwentyFourBases_exchange :
    ∀ X ∈ capTwentyFourBases, ∀ Y ∈ capTwentyFourBases, ∀ a ∈ X \ Y,
      ∃ b ∈ Y \ X, insert b (X.erase a) ∈ capTwentyFourBases := by
  intro X hX Y hY a ha
  obtain ⟨hXC, _⟩ := Finset.mem_filter.mp hX
  obtain ⟨hYC, hYL⟩ := Finset.mem_filter.mp hY
  have hXC := (Finset.mem_powersetCard.mp hXC).2
  have hYC := (Finset.mem_powersetCard.mp hYC).2
  obtain ⟨haX, haY⟩ := Finset.mem_sdiff.mp ha
  have isBase (b : Fin 10) (hb : b ∈ Y \ X)
      (h : ¬ insert b (X.erase a) ⊆ matroidCapTwentyFourLongLine) :
      insert b (X.erase a) ∈ capTwentyFourBases := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, h⟩
    rw [Finset.card_insert_of_notMem (fun he => (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase he)),
      Finset.card_erase_of_mem haX, hXC]
  by_cases h : X.erase a ⊆ matroidCapTwentyFourLongLine
  · obtain ⟨b, hbY, hbL⟩ := Finset.not_subset.mp hYL
    have hbX : b ∉ X := by
      intro hx
      exact hbL (h (Finset.mem_erase.mpr ⟨fun he => haY (he ▸ hbY), hx⟩))
    have hb := Finset.mem_sdiff.mpr ⟨hbY, hbX⟩
    exact ⟨b, hb, isBase b hb (fun he => hbL (he (Finset.mem_insert_self _ _)))⟩
  · have hYX : ¬ Y ⊆ X := by
      intro he
      have hh := Finset.eq_of_subset_of_card_le he (by omega)
      exact haY (hh ▸ haX)
    obtain ⟨b, hbY, hbX⟩ := Finset.not_subset.mp hYX
    have hb := Finset.mem_sdiff.mpr ⟨hbY, hbX⟩
    exact ⟨b, hb, isBase b hb (fun he => h (Finset.subset_insert _ _ |>.trans he))⟩

private def capTwentyFourTable : BasisTable (Fin 10) :=
  ⟨capTwentyFourBases, ⟨{0, 8, 9}, by decide⟩, capTwentyFourBases_exchange⟩

/-- The simple dual geometry of the cap-24 example. The first eight points
lie on a line, and every other line joins two points. -/
noncomputable def matroidCapTwentyFourSimpleDual : Matroid (Fin 10) :=
  capTwentyFourTable.matroid

theorem matroidFano_ground : matroidFano.E = Set.univ := fanoTable.ground

theorem matroidCapTwentyFourSimpleDual_ground : matroidCapTwentyFourSimpleDual.E = Set.univ :=
  capTwentyFourTable.ground

theorem matroidFano_rank : matroidFano.eRank = 3 :=
  fanoTable.eRank_of_mem (B := {0, 1, 3}) (by decide)

theorem matroidCapTwentyFourSimpleDual_rank : matroidCapTwentyFourSimpleDual.eRank = 3 :=
  capTwentyFourTable.eRank_of_mem (B := {0, 8, 9}) (by decide)

theorem matroidFano_loopless : matroidFano.Loopless :=
  fanoTable.loopless_of_singletonRank (by decide +kernel)

theorem matroidCapTwentyFourSimpleDual_loopless : matroidCapTwentyFourSimpleDual.Loopless :=
  capTwentyFourTable.loopless_of_singletonRank (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem matroidFano_rankOneFlats :
    matroidRankFlatFinsets matroidFano 1 = (Finset.univ : Finset (Fin 7)).image fun a => {a} := by
  rw [show matroidFano = fanoTable.matroid from rfl, fanoTable.rankFlats]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem matroidFano_rankTwoFlats :
    matroidRankFlatFinsets matroidFano 2 = matroidFanoLines := by
  rw [show matroidFano = fanoTable.matroid from rfl, fanoTable.rankFlats]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem matroidCapTwentyFourSimpleDual_rankOneFlats :
    matroidRankFlatFinsets matroidCapTwentyFourSimpleDual 1 =
      (Finset.univ : Finset (Fin 10)).image fun a => {a} := by
  rw [show matroidCapTwentyFourSimpleDual = capTwentyFourTable.matroid from rfl, capTwentyFourTable.rankFlats]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem matroidCapTwentyFourSimpleDual_rankTwoFlats :
    matroidRankFlatFinsets matroidCapTwentyFourSimpleDual 2 = matroidCapTwentyFourSimpleLines := by
  rw [show matroidCapTwentyFourSimpleDual = capTwentyFourTable.matroid from rfl, capTwentyFourTable.rankFlats]
  decide +kernel

end DaisyRips
