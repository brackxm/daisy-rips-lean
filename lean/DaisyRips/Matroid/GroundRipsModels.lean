/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FixedGirthMinimum
import Mathlib.Data.Finset.Preimage

open CategoryTheory Finset Set ContinuousMap
open scoped symmDiff Matroid

namespace DaisyRips

noncomputable section

private def independenceGroundEquiv {α : Type*} (M : Matroid α) :
    matroidIndependenceFamily (M.restrictSubtype M.E) ≃ matroidIndependenceFamily M where
  toFun I :=
    ⟨I.val.map ⟨Subtype.val, Subtype.val_injective⟩, by
      change M.Indep ((I.val.map (⟨Subtype.val, Subtype.val_injective⟩ : M.E ↪ α)) : Set α)
      rw [Finset.coe_map]
      exact Matroid.restrictSubtype_indep_iff.mp I.prop⟩
  invFun I :=
    ⟨I.val.preimage Subtype.val Subtype.val_injective.injOn, by
      change (M.restrictSubtype M.E).Indep ((I.val.preimage (Subtype.val : M.E → α) Subtype.val_injective.injOn) : Set M.E)
      rw [Finset.coe_preimage]
      exact Matroid.restrictSubtype_indep_iff_of_subset I.prop.subset_ground |>.mpr I.prop⟩
  left_inv I := Subtype.ext (Finset.preimage_map ⟨Subtype.val, Subtype.val_injective⟩ I.val)
  right_inv I := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_preimage]
    exact Set.image_preimage_eq_iff.mpr (by simpa using I.prop.subset_ground)

private def scaleTwoRipsGraphIsoOfMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {D : Set (Finset α)} {E : Set (Finset β)}
    (f : α ↪ β) (e : D ≃ E) (he : ∀ I : D, (e I).val = I.val.map f) :
    scaleTwoRipsGraph D ≃g scaleTwoRipsGraph E :=
  ⟨e, by
    intro I J
    change (e I ≠ e J ∧ (((e I).val ∆ (e J).val).card ≤ 2)) ↔
      (I ≠ J ∧ ((I.val ∆ J.val).card ≤ 2))
    have hm : (I.val ∆ J.val).map f = I.val.map f ∆ J.val.map f := by
      simp only [Finset.symmDiff_def, Finset.map_sdiff, Finset.map_union]
    rw [e.injective.ne_iff, he I, he J, ← hm, Finset.card_map]⟩

/-- Keeping only the actual matroid ground preserves the independence-family Rips graph. -/
def matroidGroundRipsGraphIso {α : Type*} [DecidableEq α] (M : Matroid α) [DecidableEq M.E] :
    scaleTwoRipsGraph (matroidIndependenceFamily (M.restrictSubtype M.E)) ≃g
      scaleTwoRipsGraph (matroidIndependenceFamily M) :=
  scaleTwoRipsGraphIsoOfMap ⟨Subtype.val, Subtype.val_injective⟩ (independenceGroundEquiv M)
    (fun _ => rfl)

private def independenceGroundRelabelEquiv {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) :
    matroidIndependenceFamily (M.restrictSubtype M.E) ≃
      matroidIndependenceFamily (N.restrictSubtype N.E) where
  toFun I :=
    ⟨I.val.map e.toEquiv.toEmbedding, by
      change (N.restrictSubtype N.E).Indep ((I.val.map e.toEquiv.toEmbedding) : Set N.E)
      rw [Finset.coe_map]
      exact (e.indep_iff (I.val : Set M.E)).mp I.prop⟩
  invFun I :=
    ⟨I.val.map e.toEquiv.symm.toEmbedding, by
      change (M.restrictSubtype M.E).Indep ((I.val.map e.toEquiv.symm.toEmbedding) : Set M.E)
      rw [Finset.coe_map]
      exact (e.symm.indep_iff (I.val : Set N.E)).mp I.prop⟩
  left_inv I := by
    apply Subtype.ext
    simp [Finset.map_map]
  right_inv I := by
    apply Subtype.ext
    simp [Finset.map_map]

/-- A ground isomorphism preserves all scale-two Rips simplices, including
when the ambient types differ. -/
def MatroidGroundIso.scaleTwoRipsGraphIso {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} (e : MatroidGroundIso M N) :
    scaleTwoRipsGraph (matroidIndependenceFamily M) ≃g
      scaleTwoRipsGraph (matroidIndependenceFamily N) :=
  (matroidGroundRipsGraphIso M).symm.trans
    ((scaleTwoRipsGraphIsoOfMap e.toEquiv.toEmbedding (independenceGroundRelabelEquiv e)
      (fun _ => rfl)).trans (matroidGroundRipsGraphIso N))

def MatroidGroundIso.scaleTwoRipsHomeomorph {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} (e : MatroidGroundIso M N) :
    geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)) ≃ₜ
      geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily N)) :=
  realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso e.scaleTwoRipsGraphIso)

/-- The sphere count uses only the finite ground and an internal enumeration. -/
def finiteMatroidSphereCount {α : Type*} (M : Matroid α) [M.Finite] : ℕ := by
  let : Fintype M.E := M.ground_finite.fintype
  let e := Fintype.equivFin M.E
  let : LinearOrder M.E := LinearOrder.lift' e e.injective
  exact explicitGlobalSphereCount (matroidIndependenceFamily (M.restrictSubtype M.E))

/-- The actual Rips complex of a finite matroid has its counted bouquet
model even in an infinite ambient type and without an ambient order. -/
theorem finiteMatroidScaleTwoRipsSphereModel {α : Type*} [DecidableEq α]
    (M : Matroid α) [M.Finite] :
    Nonempty (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)) ≃ₕ
      SphereBouquetThree (finiteMatroidSphereCount M)) := by
  let : Fintype M.E := M.ground_finite.fintype
  let e := Fintype.equivFin M.E
  let o : LinearOrder M.E := LinearOrder.lift' e e.injective
  let : LinearOrder M.E := o
  let R := M.restrictSubtype M.E
  obtain ⟨h⟩ := scaleTwoRips_countedSphereModel
    (matroidIndependenceFamily_downClosed R) (matroidIndependenceFamily_nonempty R)
  have f := realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso
    (@matroidGroundRipsGraphIso α _ M o.toDecidableEq).symm)
  exact ⟨f.trans h⟩

/-- The intrinsic count agrees with the earlier explicit count in a finite ordered ambient type. -/
theorem finiteMatroidSphereCount_eq_explicit {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) :
    finiteMatroidSphereCount M = explicitGlobalSphereCount (matroidIndependenceFamily M) :=
  sphereBouquetThree_model_count_unique (finiteMatroidScaleTwoRipsSphereModel M).some
    (scaleTwoRips_countedSphereModel (matroidIndependenceFamily_downClosed M)
      (matroidIndependenceFamily_nonempty M)).some

/-- The sphere count is invariant under isomorphism of the actual finite grounds. -/
theorem MatroidGroundIso.finiteMatroidSphereCount_eq {α β : Type}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidGroundIso M N) :
    finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  classical
  exact sphereBouquetThree_model_count_unique (finiteMatroidScaleTwoRipsSphereModel M).some
    (e.scaleTwoRipsHomeomorph.toHomotopyEquiv.trans (finiteMatroidScaleTwoRipsSphereModel N).some)

/-- The actual integral H₃ group is free on the intrinsic count. -/
def finiteMatroidScaleTwoRipsIntegralH3Iso {α : Type} [DecidableEq α] (M : Matroid α) [M.Finite] :
    integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))) ≅
      ModuleCat.of ℤ (Fin (finiteMatroidSphereCount M) → ℤ) :=
  integralSingularHomologyIso 3 (finiteMatroidScaleTwoRipsSphereModel M).some ≪≫
    sphereBouquetThreeIntegralH3Iso (finiteMatroidSphereCount M)

/-- Restricting the ambient type to the ground gives a ground isomorphism. -/
def matroidGroundRestrictionIso {α : Type*} (M : Matroid α) :
    MatroidGroundIso M (M.restrictSubtype M.E) := by
  let R := M.restrictSubtype M.E
  let e : M.E ≃ R.E :=
    { toFun := fun x => ⟨x, by simp [R]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply MatroidGroundIso.ofIndepEquiv M R e
  intro I
  change R.Indep I ↔ (R.restrictSubtype R.E).Indep (e '' I)
  rw [Matroid.restrictSubtype_indep_iff (M := R), Set.image_image]
  change R.Indep I ↔ R.Indep (id '' I)
  rw [Set.image_id]

theorem matroidGroundRestriction_eRank {α : Type*} (M : Matroid α) :
    (M.restrictSubtype M.E).eRank = M.eRank := by
  have he := (M.restrictSubtype M.E).eRank_map
    (f := Subtype.val) Subtype.val_injective.injOn
  rw [Matroid.map_val_restrictSubtype_ground_eq] at he
  exact he.symm

theorem matroidGroundRestriction_dual_eRank {α : Type*} (M : Matroid α) :
    (M.restrictSubtype M.E)✶.eRank = M✶.eRank := by
  rw [Matroid.restrictSubtype_dual]
  exact matroidGroundRestriction_eRank M✶

/-- Rank plus corank is the cardinality of the actual finite ground. -/
theorem finiteMatroidRank_add_dual_rank {α : Type*} (M : Matroid α) [M.Finite] :
    M.eRank.toNat + M✶.eRank.toNat = Nat.card M.E := by
  classical
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidRank_add_dual_rank (M.restrictSubtype M.E)
  rw [matroidGroundRestriction_eRank, matroidGroundRestriction_dual_eRank,
    ← Set.ncard_eq_toFinset_card', Matroid.restrictSubtype_ground, Set.ncard_univ] at h
  exact h

/-- The girth of a matroid with finite ground, computed on the ground itself. -/
def finiteMatroidGirth {α : Type*} (M : Matroid α) [M.Finite] : ℕ∞ := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidGirth (M.restrictSubtype M.E)

theorem matroidGroundRestriction_isCircuit_iff {α : Type*} (M : Matroid α) (C : Set M.E) :
    (M.restrictSubtype M.E).IsCircuit C ↔ M.IsCircuit (Subtype.val '' C) := by
  have hsub {T : Set M.E} : Subtype.val '' T ⊆ M.E := by
    rintro _ ⟨x, _, rfl⟩
    exact x.prop
  have hstrict (S T : Set M.E) :
      Subtype.val '' S ⊂ Subtype.val '' T ↔ S ⊂ T :=
    Subtype.val_injective.injOn.image_ssubset_image_iff (Set.subset_univ _) (Set.subset_univ _)
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.isCircuit_iff_forall_ssubset]
  have hd : (M.restrictSubtype M.E).Dep C ↔ M.Dep (Subtype.val '' C) := by
    rw [Matroid.Dep, Matroid.Dep, Matroid.restrictSubtype_ground, Matroid.restrictSubtype_indep_iff]
    exact ⟨fun h => ⟨h.1, hsub⟩, fun h => ⟨h.1, Set.subset_univ _⟩⟩
  rw [hd]
  apply and_congr_right
  intro _
  constructor
  · intro h T hT
    let S : Set M.E := Subtype.val ⁻¹' T
    have himg : Subtype.val '' S = T :=
      Set.image_preimage_eq_iff.mpr (by simpa using hT.subset.trans hsub)
    have hs : S ⊂ C := (hstrict S C).mp (by rwa [himg])
    have hi := Matroid.restrictSubtype_indep_iff.mp (h hs)
    rwa [himg] at hi
  · intro h S hS
    exact Matroid.restrictSubtype_indep_iff.mpr (h ((hstrict S C).mpr hS))

/-- The intrinsic and ambient circuit minima agree whenever the ambient enumeration exists. -/
theorem finiteMatroidGirth_eq_matroidGirth {α : Type*} [Fintype α] (M : Matroid α) :
    finiteMatroidGirth M = matroidGirth M := by
  let : Fintype M.E := M.ground_finite.fintype
  exact (matroidGroundRestrictionIso M).girth_eq.symm

theorem MatroidGroundIso.finiteMatroidGirth_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidGroundIso M N) :
    finiteMatroidGirth M = finiteMatroidGirth N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidGroundRestrictionIso M).symm.trans
    (e.trans (matroidGroundRestrictionIso N))).girth_eq

/-- The all-corank fixed-girth result needs only finiteness of the actual
ground. Neither an ambient order nor a finite ambient type is required. -/
theorem finiteMatroidSphereCount_fixedGirth_minimum {α : Type} (M : Matroid α) [M.Finite]
    (g : ℕ) (hg : 0 < g) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let K := matroidFixedGirthCandidate M✶.eRank.toNat (g - 1) (M.eRank.toNat - (g - 1))
    finiteMatroidSphereCount K ≤ finiteMatroidSphereCount M ∧
      (finiteMatroidSphereCount M = finiteMatroidSphereCount K ↔
        M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M K)) := by
  classical
  intro K
  let : Fintype M.E := M.ground_finite.fintype
  let e := Fintype.equivFin M.E
  let : LinearOrder M.E := LinearOrder.lift' e e.injective
  let R := M.restrictSubtype M.E
  have h := matroidSphereCount_fixedGirth_minimum_all R g hg
    (show matroidGirth R = (g : ℕ∞) from hG)
  have hc : R✶.eRank = M✶.eRank := matroidGroundRestriction_dual_eRank M
  have hr : R.eRank = M.eRank := matroidGroundRestriction_eRank M
  dsimp only at h
  rw [hc, hr] at h
  let : LinearOrder (Fin (M✶.eRank.toNat + (g - 1)) ⊕ Fin (M.eRank.toNat - (g - 1))) :=
    finiteSumEnumerationOrder _ _
  change (explicitGlobalSphereCount (matroidIndependenceFamily K) : ℚ) ≤
    (explicitGlobalSphereCount (matroidIndependenceFamily R) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily R) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily K) : ℚ) ↔
      M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso R K)) at h
  let i := matroidGroundRestrictionIso M
  rw [← finiteMatroidSphereCount_eq_explicit K, ← finiteMatroidSphereCount_eq_explicit R,
    ← i.finiteMatroidSphereCount_eq] at h
  refine ⟨by exact_mod_cast h.1, ⟨?_, ?_⟩⟩
  · intro hb
    rcases h.2.mp (by exact_mod_cast hb) with hl | j
    · exact Or.inl hl
    · exact Or.inr ⟨i.trans j.some⟩
  · intro hb
    have hc' : (finiteMatroidSphereCount M : ℚ) = (finiteMatroidSphereCount K : ℚ) := by
      apply h.2.mpr
      rcases hb with hl | j
      · exact Or.inl hl
      · exact Or.inr ⟨i.symm.trans j.some⟩
    exact_mod_cast hc'

theorem finiteMatroidScaleTwoRipsIntegralH3_finrank {α : Type} [DecidableEq α]
    (M : Matroid α) [M.Finite] :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
        finiteMatroidSphereCount M :=
  (finiteMatroidScaleTwoRipsIntegralH3Iso M).toLinearEquiv.finrank_eq.trans (by simp)

/-- The finite-ground comparison is also an actual integral H₃ Betti bound. -/
theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedGirth_minimum
    {α : Type} [DecidableEq α] (M : Matroid α) [M.Finite]
    (g : ℕ) (hg : 0 < g) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let K := matroidFixedGirthCandidate M✶.eRank.toNat (g - 1) (M.eRank.toNat - (g - 1))
    let b := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M))))
    let bK := Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily K))))
    bK ≤ b ∧ (b = bK ↔ M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M K)) := by
  dsimp only
  rw [finiteMatroidScaleTwoRipsIntegralH3_finrank, finiteMatroidScaleTwoRipsIntegralH3_finrank]
  exact finiteMatroidSphereCount_fixedGirth_minimum M g hg hG

end
end DaisyRips
