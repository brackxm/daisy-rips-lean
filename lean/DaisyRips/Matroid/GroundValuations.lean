/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundNullityOne
import DaisyRips.Matroid.PolytopeValuations

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Extend ground coordinates to the ambient type, setting the other coordinates to zero. -/
private def extendGroundCoordinates {α : Type*} (E : Set α) :
    (E → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun x a := if h : a ∈ E then x ⟨a, h⟩ else 0
  map_add' x y := by
    funext a
    by_cases h : a ∈ E <;> simp [h]
  map_smul' c x := by
    funext a
    by_cases h : a ∈ E <;> simp [h]

private theorem extendGroundCoordinates_injective {α : Type*} (E : Set α) :
    Function.Injective (extendGroundCoordinates E) := by
  intro x y h
  funext a
  simpa [extendGroundCoordinates, a.prop] using congrFun h a.val

private theorem extendGroundCoordinates_basisVector {α : Type*} {E : Set α}
    (B : Finset E) :
    extendGroundCoordinates E (matroidBasisVector B) =
      matroidBasisVector (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  funext a
  by_cases ha : a ∈ E
  · have hm : a ∈ B.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨a, ha⟩ : E) ∈ B := by
      exact Finset.mem_map' (⟨Subtype.val, Subtype.val_injective⟩ : E ↪ α) (a := ⟨a, ha⟩)
    simp [extendGroundCoordinates, matroidBasisVector, ha, hm]
  · have hm : a ∉ B.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rintro hm
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hm
      exact ha b.prop
    simp [extendGroundCoordinates, matroidBasisVector, ha, hm]

private theorem matroidBasePolytope_image_groundRestriction {α : Type*}
    (M : Matroid α) {E : Set α} (hE : M.E = E) :
    extendGroundCoordinates E '' matroidBasePolytope (M.restrictSubtype E) =
      matroidBasePolytope M := by
  subst E
  let f : M.E ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hb (B : Finset M.E) :
      (M.restrictSubtype M.E).IsBase (B : Set M.E) ↔ M.IsBase (↑(B.map f) : Set α) := by
    rw [Finset.coe_map, Matroid.restrictSubtype_ground_isBase_iff]
    rfl
  unfold matroidBasePolytope
  rw [LinearMap.image_convexHull, Set.image_image]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨B.map f, (hb B).mp hB, (extendGroundCoordinates_basisVector B).symm⟩
  · rintro _ ⟨B, hB, rfl⟩
    change M.IsBase (B : Set α) at hB
    let C := B.preimage f f.injective.injOn
    have hMap : C.map f = B := by
      apply Finset.coe_injective
      rw [Finset.coe_map, Finset.coe_preimage, Set.image_preimage_eq_of_subset]
      exact hB.subset_ground.trans (fun a ha => ⟨⟨a, ha⟩, rfl⟩)
    refine ⟨C, (hb C).mpr (hMap ▸ hB), ?_⟩
    change extendGroundCoordinates M.E (matroidBasisVector C) = matroidBasisVector B
    rw [extendGroundCoordinates_basisVector, show C.map ⟨Subtype.val, Subtype.val_injective⟩ = B from hMap]

/-- Every indicator relation on a shared ground remains a relation after
restricting all the matroids to that ground as their ambient type. -/
theorem MatroidBasePolytopeRelation.restrictSubtype {ι α : Type*}
    {s : Finset ι} {w : ι → ℤ} {M : ι → Matroid α}
    (h : MatroidBasePolytopeRelation s w M)
    {E : Set α} (hE : ∀ i, (M i).E = E) :
    MatroidBasePolytopeRelation s w (fun i => (M i).restrictSubtype E) := by
  intro x
  have hm (i : ι) : x ∈ matroidBasePolytope ((M i).restrictSubtype E) ↔
      extendGroundCoordinates E x ∈ matroidBasePolytope (M i) := by
    rw [← matroidBasePolytope_image_groundRestriction (M i) (hE i)]
    exact ⟨Set.mem_image_of_mem _, fun ⟨y, hy, he⟩ =>
      (extendGroundCoordinates_injective E he) ▸ hy⟩
  simpa only [hm] using h (extendGroundCoordinates E x)

private def matroidFixedGroundIso {α : Type*} (M : Matroid α)
    {E : Set α} (hE : M.E = E) : MatroidGroundIso M (M.restrictSubtype E) := by
  subst E
  exact matroidGroundRestrictionIso M

private theorem fixedGroundRestriction_rank {α : Type*} (M : Matroid α)
    {E : Set α} (hE : M.E = E) : (M.restrictSubtype E).eRank = M.eRank :=
  (matroidFixedGroundIso M hE).eRank_eq.symm

private theorem fixedGroundRestriction_groundToFinset {α : Type*} (M : Matroid α)
    (E : Set α) [Fintype E] : (M.restrictSubtype E).E.toFinset = Finset.univ := by
  ext e
  simp

/-- All chain Tutte polynomials are valuative on a finite ground
in any ambient type. -/
theorem finiteMatroidChainTutte_valuative {ι α : Type*}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r k : ℕ) (hE : ∀ i, (M i).E = (E : Set α))
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • finiteMatroidChainTutte (M i) k) = 0 := by
  let R (i : ι) := (M i).restrictSubtype (E : Set α)
  have he (i : ι) : finiteMatroidChainTutte (M i) k = matroidChainTutte (R i) k :=
    ((matroidFixedGroundIso (M i) (hE i)).finiteMatroidChainTutte_eq k).trans
      (finiteMatroidChainTutte_eq_ambient (R i) k)
  simp only [he]
  exact matroidChainTutte_valuative s w R (h.restrictSubtype hE) Finset.univ r k
    (fun i => fixedGroundRestriction_groundToFinset (M i) _) (fun i => by
      change ((M i).restrictSubtype (E : Set α)).eRank.toNat = r
      rw [fixedGroundRestriction_rank (M i) (hE i), hr i])

/-- Derksen's invariant is valuative over integer coefficients on a finite ground
in any ambient type. -/
theorem finiteMatroidGInvariant_valuative {ι α : Type*}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (hE : ∀ i, (M i).E = (E : Set α)) :
    (∑ i ∈ s, w i •
      Finsupp.mapRange (Nat.cast : ℕ → ℤ) (by simp) (finiteMatroidGInvariant (M i))) = 0 := by
  let R (i : ι) := (M i).restrictSubtype (E : Set α)
  have he (i : ι) : finiteMatroidGInvariant (M i) = matroidGInvariant (R i) :=
    ((matroidFixedGroundIso (M i) (hE i)).finiteMatroidGInvariant_eq).trans
      (finiteMatroidGInvariant_eq_ambient (R i))
  simp only [he]
  exact matroidGInvariant_valuative s w R (h.restrictSubtype hE) Finset.univ
    (fun i => fixedGroundRestriction_groundToFinset (M i) _)

/-- The second chain Whitney polynomial is a valuation on a finite ground
in any ambient type. -/
theorem finiteMatroidSecondChainWhitney_valuative {ι α : Type*}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E = (E : Set α))
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • finiteMatroidSecondChainWhitney (M i)) = 0 := by
  let R (i : ι) := (M i).restrictSubtype (E : Set α)
  have he (i : ι) : finiteMatroidSecondChainWhitney (M i) = matroidSecondChainWhitney (R i) :=
    ((matroidFixedGroundIso (M i) (hE i)).finiteMatroidSecondChainWhitney_eq).trans
      (finiteMatroidSecondChainWhitney_eq_ambient (R i))
  simp only [he]
  exact matroidSecondChainWhitney_valuative s w R (h.restrictSubtype hE) Finset.univ r
    (fun i => fixedGroundRestriction_groundToFinset (M i) _) (fun i => by
      change ((M i).restrictSubtype (E : Set α)).eRank.toNat = r
      rw [fixedGroundRestriction_rank (M i) (hE i), hr i])

/-- The finite-ground nullity-one profile is a valuation over integer coefficients. -/
theorem finiteMatroidNullityOneProfile_valuative {ι α : Type*}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E = (E : Set α))
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • MvPolynomial.map (Nat.castRingHom ℤ) (finiteMatroidNullityOneProfile (M i))) = 0 := by
  have hp := congrArg (matroidNullityOneChainSpecialization r)
    (finiteMatroidSecondChainWhitney_valuative s w M h E r hE hr)
  have hs (i : ι) :
      matroidNullityOneChainSpecialization r (finiteMatroidSecondChainWhitney (M i)) =
        MvPolynomial.map (Nat.castRingHom ℤ) (finiteMatroidNullityOneProfile (M i)) := by
    rw [← hr i, ← finiteMatroidNullityOneProfile_eq_chainSpecialization]
  simpa only [map_zero, map_sum, map_zsmul, hs] using hp

/-- The finite-ground circuit polynomial is a valuation over integer coefficients. -/
theorem finiteMatroidCircuitPolynomial_valuative {ι α : Type*}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E = (E : Set α))
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • (finiteMatroidCircuitPolynomial (M i)).map (Nat.castRingHom ℤ)) = 0 := by
  have hc := congrArg (matroidCircuitPolynomialFromSecondChainWhitney r)
    (finiteMatroidSecondChainWhitney_valuative s w M h E r hE hr)
  have hs (i : ι) :
      matroidCircuitPolynomialFromSecondChainWhitney r (finiteMatroidSecondChainWhitney (M i)) =
        (finiteMatroidCircuitPolynomial (M i)).map (Nat.castRingHom ℤ) := by
    let : Fintype (M i).E := (M i).ground_finite.fintype
    rw [← hr i, ← matroidGroundRestriction_eRank (M i)]
    exact matroidCircuitPolynomialFromSecondChainWhitney_apply ((M i).restrictSubtype (M i).E)
  simpa only [map_zero, map_sum, map_zsmul, hs] using hc

/-- The sphere count is a valuation without an ambient finiteness or order assumption. -/
theorem finiteMatroidSphereCount_valuative {ι : Type*} {α : Type}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E = (E : Set α))
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • (finiteMatroidSphereCount (M i) : ℤ)) = 0 := by
  let R (i : ι) := (M i).restrictSubtype (E : Set α)
  let e := Fintype.equivFin (E : Set α)
  let : LinearOrder (E : Set α) := LinearOrder.lift' e e.injective
  have he (i : ι) : finiteMatroidSphereCount (M i) =
      explicitGlobalSphereCount (matroidIndependenceFamily (R i)) :=
    ((matroidFixedGroundIso (M i) (hE i)).finiteMatroidSphereCount_eq).trans
      (finiteMatroidSphereCount_eq_explicit (R i))
  simp only [he]
  exact matroidSphereCount_valuative s w R (h.restrictSubtype hE) Finset.univ r
    (fun i => fixedGroundRestriction_groundToFinset (M i) _) (fun i => by
      change ((M i).restrictSubtype (E : Set α)).eRank.toNat = r
      rw [fixedGroundRestriction_rank (M i) (hE i), hr i])

/-- The same indicator relations hold for the actual integral third homology ranks. -/
theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_valuative {ι : Type*} {α : Type}
    [DecidableEq α] (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E = (E : Set α))
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily (M i))))) : ℤ)) = 0 := by
  simpa only [finiteMatroidScaleTwoRipsIntegralH3_finrank] using
    finiteMatroidSphereCount_valuative s w M h E r hE hr

end

end DaisyRips
