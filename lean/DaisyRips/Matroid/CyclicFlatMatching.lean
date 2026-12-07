/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CyclicFlatCounts

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def flatCyclicCoreTag {α : Type*} (M : Matroid α) (X : {X : Set α // M.IsFlat X}) :
    {F : Set α // matroidIsCyclicFlat M F} :=
  ⟨matroidCyclicCore M X.val, matroidIsCyclicFlat_cyclicCore_of_flat X.prop⟩

private abbrev IndependentFlatFamily {α : Type*} (M : Matroid α) (k : ℕ) :=
  {J : Set α // M.Indep J ∧ M.IsFlat J ∧ J.ncard = k}

private def flatCoreFiberLayerEquiv {α : Type*} (M : Matroid α)
    (F : {F : Set α // matroidIsCyclicFlat M F}) :
    {X : {X : Set α // M.IsFlat X} // flatCyclicCoreTag M X = F} ≃
      Σ k : ℕ, IndependentFlatFamily (M ／ F.val) k := by
  let a : {X : {X : Set α // M.IsFlat X} // flatCyclicCoreTag M X = F} ≃
      {X : Set α // M.IsFlat X ∧ matroidCyclicCore M X = F.val} :=
    { toFun := fun X => ⟨X.val.val, X.val.prop, congrArg Subtype.val X.prop⟩
      invFun := fun X => ⟨⟨X.val, X.prop.1⟩, Subtype.ext X.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b := matroidFlatCoreFiberEquiv M F.prop
  let c : (Σ k : ℕ, {J : {J : Set α // (M ／ F.val).Indep J ∧ (M ／ F.val).IsFlat J} //
        J.val.ncard = k}) ≃ Σ k : ℕ, IndependentFlatFamily (M ／ F.val) k :=
    Equiv.sigmaCongrRight fun k =>
      { toFun := fun J => ⟨J.val.val, J.val.prop.1, J.val.prop.2, J.prop⟩
        invFun := fun J => ⟨⟨J.val, J.prop.1, J.prop.2.1⟩, J.prop.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact a.trans (b.trans ((Equiv.sigmaFiberEquiv fun J => J.val.ncard).symm.trans c))

private def flatLayersEquiv {α : Type*} (M : Matroid α) :
    {X : Set α // M.IsFlat X} ≃
      Σ F : {F : Set α // matroidIsCyclicFlat M F}, Σ k : ℕ,
        IndependentFlatFamily (M ／ F.val) k :=
  (Equiv.sigmaFiberEquiv (flatCyclicCoreTag M)).symm.trans
    (Equiv.sigmaCongrRight (flatCoreFiberLayerEquiv M))

private theorem flatLayersEquiv_fst {α : Type*} (M : Matroid α) (X : {X : Set α // M.IsFlat X}) :
    (flatLayersEquiv M X).1 = flatCyclicCoreTag M X :=
  rfl

private theorem flatLayersEquiv_size {α : Type*} (M : Matroid α) [M.Finite]
    (X : {X : Set α // M.IsFlat X}) :
    (X.val.encard : ℕ∞) = (flatLayersEquiv M X).1.val.encard + ↑(flatLayersEquiv M X).2.1 := by
  change X.val.encard = (matroidCyclicCore M X.val).encard + ↑(X.val \ matroidCyclicCore M X.val).ncard
  have hf : (X.val \ matroidCyclicCore M X.val).Finite :=
    M.ground_finite.subset (Set.sdiff_subset.trans X.prop.subset_ground)
  rw [hf.cast_ncard_eq, add_comm]
  exact (Set.encard_sdiff_add_encard_of_subset
    (show matroidCyclicCore M X.val ⊆ X.val from Set.sdiff_subset)).symm

/-- Configurations match flats by their sizes and cyclic cores, and therefore
also match the configurations of their restrictions. -/
theorem MatroidCyclicFlatConfigIso.exists_flatEquiv {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidCyclicFlatConfigIso M N) :
    ∃ i : {X : Set α // M.IsFlat X} ≃ {Y : Set β // N.IsFlat Y}, ∀ X,
      X.val.encard = (i X).val.encard ∧
        Nonempty (MatroidCyclicFlatConfigIso (M ↾ X.val) (N ↾ (i X).val)) := by
  let J (F : {F : Set α // matroidIsCyclicFlat M F}) (k : ℕ) :
      IndependentFlatFamily (M ／ F.val) k ≃ IndependentFlatFamily (N ／ (e.toOrderIso F).val) k :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (e.contract F).independentFlatLayerCount_eq k)
  let t : (Σ F : {F // matroidIsCyclicFlat M F}, Σ k : ℕ, IndependentFlatFamily (M ／ F.val) k) ≃
      (Σ F : {F // matroidIsCyclicFlat N F}, Σ k : ℕ, IndependentFlatFamily (N ／ F.val) k) :=
    Equiv.sigmaCongr e.toOrderIso.toEquiv fun F => Equiv.sigmaCongrRight (J F)
  let i := (flatLayersEquiv M).trans (t.trans (flatLayersEquiv N).symm)
  refine ⟨i, fun X => ?_⟩
  have h : flatLayersEquiv N (i X) = t (flatLayersEquiv M X) :=
    (flatLayersEquiv N).apply_symm_apply _
  have hcore := congrArg Sigma.fst h
  change (flatLayersEquiv N (i X)).1 = e.toOrderIso (flatLayersEquiv M X).1 at hcore
  have hk := congrArg (fun p => p.2.1) h
  change (flatLayersEquiv N (i X)).2.1 = (flatLayersEquiv M X).2.1 at hk
  have hb : X.val.encard = (i X).val.encard := by
    rw [flatLayersEquiv_size M X, flatLayersEquiv_size N (i X)]
    exact congrArg₂ (· + ·) ((e.card_eq _).trans
      (congrArg (fun F : {F // matroidIsCyclicFlat N F} => F.val.encard) hcore).symm)
      (congrArg (fun k : ℕ => (k : ℕ∞)) hk.symm)
  rw [flatLayersEquiv_fst, flatLayersEquiv_fst] at hcore
  exact ⟨hb, ⟨e.restrictFlat X.prop (i X).prop hcore.symm hb⟩⟩

end

end DaisyRips
