/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundDeletionContraction

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem powerset_map_eq {α β : Type*} (f : α ↪ β) (S : Finset α) :
    (S.map f).powerset = S.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  ext T
  simp only [Finset.mem_powerset, Finset.mem_map]
  rw [Finset.subset_map_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, rfl⟩

private theorem secondChainWhitney_mapEmbedding {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (f : α ↪ β) :
    matroidSecondChainWhitney (M.mapEmbedding f) = matroidSecondChainWhitney M := by
  have hGround : (M.mapEmbedding f).E.toFinset = M.E.toFinset.map f := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset, Finset.coe_map, Set.coe_toFinset]
    rfl
  have hRank (S : Finset α) (hS : S ⊆ M.E.toFinset) :
      matroidFinsetRank (M.mapEmbedding f) (S.map f) = matroidFinsetRank M S := by
    have h : (S : Set α) ⊆ M.E := by
      simpa only [Finset.coe_subset, Set.coe_toFinset] using
        (Finset.coe_subset.mpr hS : (S : Set α) ⊆ ↑M.E.toFinset)
    unfold matroidFinsetRank Matroid.mapEmbedding
    rw [Finset.coe_map, M.eRk_map f.injective.injOn h]
  unfold matroidSecondChainWhitney
  rw [hGround, powerset_map_eq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro B hB
  change (∑ A ∈ (B.map f).powerset,
    MvPolynomial.monomial (matroidChainExponents (M.mapEmbedding f) A (B.map f)) 1) = _
  rw [powerset_map_eq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro A hA
  have hB' := Finset.mem_powerset.mp hB
  change MvPolynomial.monomial (matroidChainExponents (M.mapEmbedding f) (A.map f) (B.map f)) 1 =
    MvPolynomial.monomial (matroidChainExponents M A B) 1
  rw [matroidChainExponents, matroidChainExponents, hRank B hB',
    hRank A ((Finset.mem_powerset.mp hA).trans hB'), Finset.card_map, Finset.card_map]
  rw [Matroid.mapEmbedding, M.eRank_map]

theorem MatroidGroundIso.secondChainWhitney_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (i : MatroidGroundIso M N) :
    matroidSecondChainWhitney M = matroidSecondChainWhitney N := by
  have hM := secondChainWhitney_mapEmbedding (M.restrictSubtype M.E)
    (⟨Subtype.val, Subtype.val_injective⟩ : M.E ↪ α)
  have hN := secondChainWhitney_mapEmbedding (N.restrictSubtype N.E)
    (⟨Subtype.val, Subtype.val_injective⟩ : N.E ↪ β)
  simp only [Matroid.mapEmbedding, Function.Embedding.coeFn_mk,
    Matroid.map_val_restrictSubtype_ground_eq] at hM hN
  have h := secondChainWhitney_mapEmbedding (M.restrictSubtype M.E) i.toEquiv.toEmbedding
  change matroidSecondChainWhitney ((M.restrictSubtype M.E).mapEquiv i.toEquiv) = _ at h
  rw [i.map_eq] at h
  exact hM.trans (h.symm.trans hN.symm)

theorem MatroidGroundIso.eRank_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (i : MatroidGroundIso M N) : M.eRank = N.eRank := by
  have h : ((M.restrictSubtype M.E).mapEquiv i.toEquiv).eRank =
      (M.restrictSubtype M.E).eRank :=
    (M.restrictSubtype M.E).eRank_map i.toEquiv.injective.injOn
  rw [i.map_eq, matroidGroundRestriction_eRank, matroidGroundRestriction_eRank] at h
  exact h.symm

theorem MatroidGroundIso.nullityOneProfile_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (i : MatroidGroundIso M N) :
    matroidNullityOneProfile M = matroidNullityOneProfile N := by
  apply MvPolynomial.map_injective (f := Nat.castRingHom ℤ) Int.ofNat_injective
  rw [matroidNullityOneProfile_eq_chainSpecialization,
    matroidNullityOneProfile_eq_chainSpecialization, i.eRank_eq, i.secondChainWhitney_eq]

theorem MatroidGroundIso.circuitPolynomial_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (i : MatroidGroundIso M N) :
    matroidCircuitPolynomial M = matroidCircuitPolynomial N := by
  apply Polynomial.map_injective (f := Nat.castRingHom ℤ) Int.ofNat_injective
  rw [← matroidCircuitPolynomialFromSecondChainWhitney_apply,
    ← matroidCircuitPolynomialFromSecondChainWhitney_apply, i.eRank_eq, i.secondChainWhitney_eq]

/-- The second chain Whitney polynomial enumerated on the finite ground. -/
def finiteMatroidSecondChainWhitney {α : Type*} (M : Matroid α) [M.Finite] :
    MvPolynomial (Bool × Bool) ℤ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidSecondChainWhitney (M.restrictSubtype M.E)

/-- The second chain Tutte polynomial enumerated on the finite ground. -/
def finiteMatroidSecondChainTutte {α : Type*} (M : Matroid α) [M.Finite] :
    MvPolynomial (Bool × Bool) ℤ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidSecondChainTutte (M.restrictSubtype M.E)

theorem finiteMatroidSecondChainWhitney_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) : finiteMatroidSecondChainWhitney M = matroidSecondChainWhitney M := by
  let : Fintype M.E := M.ground_finite.fintype
  exact (matroidGroundRestrictionIso M).secondChainWhitney_eq.symm

theorem finiteMatroidSecondChainTutte_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) : finiteMatroidSecondChainTutte M = matroidSecondChainTutte M := by
  change _ = MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x - 1)
    (matroidSecondChainWhitney M)
  rw [← finiteMatroidSecondChainWhitney_eq_ambient M]
  rfl

theorem MatroidGroundIso.finiteMatroidSecondChainWhitney_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (i : MatroidGroundIso M N) :
    finiteMatroidSecondChainWhitney M = finiteMatroidSecondChainWhitney N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidGroundRestrictionIso M).symm.trans
    (i.trans (matroidGroundRestrictionIso N))).secondChainWhitney_eq

theorem MatroidGroundIso.finiteMatroidSecondChainTutte_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (i : MatroidGroundIso M N) :
    finiteMatroidSecondChainTutte M = finiteMatroidSecondChainTutte N :=
  congrArg (MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x - 1))
    i.finiteMatroidSecondChainWhitney_eq

/-- Finite-ground sufficiency for the sphere count, including infinite ambient types. -/
theorem finiteMatroidSphereCount_eq_of_secondChainTutte_eq
    {α β : Type} (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    (h : finiteMatroidSecondChainTutte M = finiteMatroidSecondChainTutte N) :
    finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  let : LinearOrder M.E := LinearOrder.lift' (Fintype.equivFin M.E) (Fintype.equivFin M.E).injective
  let : LinearOrder N.E := LinearOrder.lift' (Fintype.equivFin N.E) (Fintype.equivFin N.E).injective
  rw [(matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq,
    (matroidGroundRestrictionIso N).finiteMatroidSphereCount_eq,
    finiteMatroidSphereCount_eq_explicit, finiteMatroidSphereCount_eq_explicit]
  exact matroidSphereCount_eq_of_secondChainTutte_eq _ _ h

theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_eq_of_secondChainTutte_eq
    {α β : Type} [DecidableEq α] [DecidableEq β] (M : Matroid α) (N : Matroid β)
    [M.Finite] [N.Finite] (h : finiteMatroidSecondChainTutte M = finiteMatroidSecondChainTutte N) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily N)))) := by
  rw [finiteMatroidScaleTwoRipsIntegralH3_finrank, finiteMatroidScaleTwoRipsIntegralH3_finrank]
  exact finiteMatroidSphereCount_eq_of_secondChainTutte_eq M N h

/-- The nullity-one profile for a matroid with finite ground. -/
def finiteMatroidNullityOneProfile {α : Type*} (M : Matroid α) [M.Finite] :
    MvPolynomial Bool ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidNullityOneProfile (M.restrictSubtype M.E)

/-- The overlap profile for a marked element of a finite ground. -/
def finiteMatroidNullityOneOverlap {α : Type*} (M : Matroid α) [M.Finite] (e : M.E) :
    MvPolynomial Bool ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidNullityOneOverlap (M.restrictSubtype M.E) e

/-- The circuit polynomial for a matroid with finite ground. -/
def finiteMatroidCircuitPolynomial {α : Type*} (M : Matroid α) [M.Finite] : Polynomial ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidCircuitPolynomial (M.restrictSubtype M.E)

/-- The pointed overlap polynomial for a marked element of a finite ground. -/
def finiteMatroidPointedOverlapPolynomial {α : Type*} (M : Matroid α) [M.Finite]
    (e : M.E) : Polynomial ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidPointedOverlapPolynomial (M.restrictSubtype M.E) e

/-- The contribution of the circuits through the marked element, in the degree
used by the contracted circuit polynomial. -/
def finiteMatroidPointedCircuitPolynomial {α : Type*} (M : Matroid α) [M.Finite]
    (e : M.E) : Polynomial ℕ :=
  letI : Fintype M.E := M.ground_finite.fintype
  matroidPointedCircuitPolynomial (M.restrictSubtype M.E) e

theorem finiteMatroidNullityOneProfile_eq_chainSpecialization {α : Type*}
    (M : Matroid α) [M.Finite] :
    MvPolynomial.map (Nat.castRingHom ℤ) (finiteMatroidNullityOneProfile M) =
      matroidNullityOneChainSpecialization M.eRank.toNat (finiteMatroidSecondChainWhitney M) := by
  let : Fintype M.E := M.ground_finite.fintype
  rw [← matroidGroundRestriction_eRank M]
  exact matroidNullityOneProfile_eq_chainSpecialization (M.restrictSubtype M.E)

theorem finiteMatroidNullityOneProfile_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) : finiteMatroidNullityOneProfile M = matroidNullityOneProfile M := by
  let : Fintype M.E := M.ground_finite.fintype
  exact (matroidGroundRestrictionIso M).nullityOneProfile_eq.symm

theorem finiteMatroidCircuitPolynomial_eq_ambient {α : Type*} [Fintype α]
    (M : Matroid α) : finiteMatroidCircuitPolynomial M = matroidCircuitPolynomial M := by
  let : Fintype M.E := M.ground_finite.fintype
  exact (matroidGroundRestrictionIso M).circuitPolynomial_eq.symm

theorem MatroidGroundIso.finiteMatroidNullityOneProfile_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (i : MatroidGroundIso M N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidGroundRestrictionIso M).symm.trans
    (i.trans (matroidGroundRestrictionIso N))).nullityOneProfile_eq

theorem MatroidGroundIso.finiteMatroidCircuitPolynomial_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (i : MatroidGroundIso M N) :
    finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidGroundRestrictionIso M).symm.trans
    (i.trans (matroidGroundRestrictionIso N))).circuitPolynomial_eq

private def groundDeleteElemIso {α : Type*} (M : Matroid α) (e : M.E) :
    MatroidGroundIso (M.restrictSubtype M.E ＼ {e}) (M ＼ {e.val}) := by
  simpa only [Set.image_singleton] using matroidGroundRestrictionDeleteIso M {e}

private def groundContractElemIso {α : Type*} (M : Matroid α) (e : M.E) :
    MatroidGroundIso (M.restrictSubtype M.E ／ {e}) (M ／ {e.val}) := by
  simpa only [Set.image_singleton] using matroidGroundRestrictionContractIso M {e}

/-- On a common nullity-one set, both minors have the same restriction,
because their unique circuits agree. -/
theorem matroidNullityOneOverlap_restrict_eq {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) {B : Finset α}
    (hD : B ∈ matroidNullityOneFinsets (M ＼ {e}))
    (hK : B ∈ matroidNullityOneFinsets (M ／ {e})) :
    (M ＼ {e}) ↾ (B : Set α) = (M ／ {e}) ↾ (B : Set α) := by
  have hBD := ((mem_matroidNullityOneFinsets _ _).mp hD).1
  have hI := (matroidNullityOne_mem_insert_nonloop_iff M he hBD).mpr hK
  obtain ⟨hCB, hC⟩ := matroidNullityOneCircuit_spec _ hD
  have heC : e ∉ matroidNullityOneCircuit (M ＼ {e}) B := fun h =>
    (hC.subset_ground h).2 (Set.mem_singleton e)
  have hc : matroidNullityOneCircuit (M ／ {e}) B = matroidNullityOneCircuit (M ＼ {e}) B := by
    rw [matroidNullityOneCircuit_contractElem M he hK,
      matroidNullityOneCircuit_eq M hI (hCB.trans (Finset.subset_insert _ _)) hC.of_delete,
      Finset.erase_eq_of_notMem heC]
  have hUnique (P : Matroid α) (hP : B ∈ matroidNullityOneFinsets P)
      (S : Set α) (hS : S ⊆ (B : Set α)) :
      (P ↾ (B : Set α)).IsCircuit S ↔ S = (matroidNullityOneCircuit P B : Set α) := by
    have hBE : (B : Set α) ⊆ P.E := by
      simpa only [Set.coe_toFinset] using
        (Finset.coe_subset.mpr ((mem_matroidNullityOneFinsets _ _).mp hP).1)
    rw [Matroid.restrict_isCircuit_iff hBE, and_iff_left hS]
    constructor
    · intro h
      have h' := matroidNullityOneCircuit_eq P hP (C := S.toFinset)
        (Finset.coe_subset.mp (by simpa only [Set.coe_toFinset] using hS))
        (by simpa only [Set.coe_toFinset] using h)
      simpa only [Set.coe_toFinset] using (congrArg (fun T : Finset α => (T : Set α)) h').symm
    · rintro rfl
      exact (matroidNullityOneCircuit_spec P hP).2
  apply Matroid.ext_isCircuit (by simp)
  intro S hS
  have hSB : S ⊆ (B : Set α) := by simpa only [Matroid.restrict_ground_eq] using hS
  rw [hUnique _ hD S hSB, hUnique _ hK S hSB, hc]

theorem finiteMatroidNullityOneProfile_delete_contraction {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsNonloop e.val) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile (M ＼ {e.val}) +
      MvPolynomial.X false * finiteMatroidNullityOneProfile (M ／ {e.val}) +
      MvPolynomial.X false * MvPolynomial.X true * finiteMatroidNullityOneOverlap M e := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidNullityOneProfile_delete_contraction (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)
  rw [← finiteMatroidNullityOneProfile_eq_ambient (M.restrictSubtype M.E ＼ {e}),
    ← finiteMatroidNullityOneProfile_eq_ambient (M.restrictSubtype M.E ／ {e}),
    (groundDeleteElemIso M e).finiteMatroidNullityOneProfile_eq,
    (groundContractElemIso M e).finiteMatroidNullityOneProfile_eq] at h
  exact h

theorem finiteMatroidNullityOneProfile_loop {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsLoop e.val) :
    letI : Fintype M.E := M.ground_finite.fintype
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile (M ＼ {e.val}) +
      MvPolynomial.X false * ∑ B ∈
        (matroidIndependenceFamily (M.restrictSubtype M.E ＼ {e})).toFinset,
        (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ B.card := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidNullityOneProfile_loop (M.restrictSubtype M.E)
    ((matroidGroundRestriction_loop_iff M e).mpr he)
  rw [← finiteMatroidNullityOneProfile_eq_ambient (M.restrictSubtype M.E ＼ {e}),
    (groundDeleteElemIso M e).finiteMatroidNullityOneProfile_eq] at h
  exact h

theorem finiteMatroidNullityOneProfile_coloop {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsColoop e.val) :
    finiteMatroidNullityOneProfile M = (1 + MvPolynomial.X false * (1 + MvPolynomial.X true)) *
      finiteMatroidNullityOneProfile (M ／ {e.val}) := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidNullityOneProfile_coloop (M.restrictSubtype M.E)
    ((matroidGroundRestriction_coloop_iff M e).mpr he)
  rw [← finiteMatroidNullityOneProfile_eq_ambient (M.restrictSubtype M.E ／ {e}),
    (groundContractElemIso M e).finiteMatroidNullityOneProfile_eq] at h
  exact h

theorem finiteMatroidCircuitPolynomial_delete_contraction {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsNonloop e.val) :
    finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial (M ＼ {e.val}) +
      finiteMatroidPointedOverlapPolynomial M e +
      Polynomial.X * finiteMatroidPointedCircuitPolynomial M e := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidCircuitPolynomial_delete_contraction (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)
  rw [← finiteMatroidCircuitPolynomial_eq_ambient (M.restrictSubtype M.E ＼ {e}),
    (groundDeleteElemIso M e).finiteMatroidCircuitPolynomial_eq] at h
  exact h

theorem finiteMatroidCircuitPolynomial_contractElem_eq_overlap_add_pointed {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsNonloop e.val) :
    finiteMatroidCircuitPolynomial (M ／ {e.val}) =
      finiteMatroidPointedOverlapPolynomial M e + finiteMatroidPointedCircuitPolynomial M e := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)
  rw [← finiteMatroidCircuitPolynomial_eq_ambient (M.restrictSubtype M.E ／ {e}),
    (groundContractElemIso M e).finiteMatroidCircuitPolynomial_eq] at h
  exact h

theorem finiteMatroidCircuitPolynomial_delete_coloop {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsColoop e.val) :
    finiteMatroidCircuitPolynomial M = 2 * finiteMatroidCircuitPolynomial (M ／ {e.val}) := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidCircuitPolynomial_delete_coloop (M.restrictSubtype M.E)
    ((matroidGroundRestriction_coloop_iff M e).mpr he)
  rw [← finiteMatroidCircuitPolynomial_eq_ambient (M.restrictSubtype M.E ／ {e}),
    (groundContractElemIso M e).finiteMatroidCircuitPolynomial_eq] at h
  exact h

theorem finiteMatroidCircuitPolynomial_delete_loop {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsLoop e.val) :
    letI : Fintype M.E := M.ground_finite.fintype
    finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial (M ＼ {e.val}) +
      Polynomial.C (matroidIndependentSetCount (M.restrictSubtype M.E ＼ {e})) := by
  let : Fintype M.E := M.ground_finite.fintype
  have h := matroidCircuitPolynomial_delete_loop (M.restrictSubtype M.E)
    ((matroidGroundRestriction_loop_iff M e).mpr he)
  rw [← finiteMatroidCircuitPolynomial_eq_ambient (M.restrictSubtype M.E ＼ {e}),
    (groundDeleteElemIso M e).finiteMatroidCircuitPolynomial_eq] at h
  exact h

/-- The pointed circuit sum enumerates only subsets of the actual ground. -/
theorem finiteMatroidPointedOverlapPolynomial_eq_sum_circuits {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) (he : M.IsNonloop e.val) :
    letI : Fintype M.E := M.ground_finite.fintype
    let R := M.restrictSubtype M.E
    finiteMatroidPointedOverlapPolynomial M e =
      ∑ C ∈ (matroidCircuitFinsets R).filter (fun C : Finset M.E => e ∉ R.closure (C : Set M.E)),
        matroidIndependentSetCount (R ／ (R.closure (C : Set M.E) ∪ {e})) •
          Polynomial.X ^ (C.card - 1) := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidPointedOverlapPolynomial_eq_sum_circuits (M.restrictSubtype M.E)
    ((matroidGroundRestriction_nonloop_iff M e).mpr he)

theorem finiteMatroidNullityOneProfile_specialization {α : Type*}
    (M : Matroid α) [M.Finite] :
    matroidNullityOneLaurentSpecialization (finiteMatroidNullityOneProfile M) =
      LaurentPolynomial.T 1 *
        Polynomial.toLaurent ((finiteMatroidCircuitPolynomial M).map (Nat.castRingHom ℤ)) := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidNullityOneProfile_specialization (M.restrictSubtype M.E)

theorem finiteMatroidNullityOneOverlap_specialization {α : Type*}
    (M : Matroid α) [M.Finite] (e : M.E) :
    matroidNullityOneLaurentSpecialization (finiteMatroidNullityOneOverlap M e) =
      LaurentPolynomial.T 1 *
        Polynomial.toLaurent ((finiteMatroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℤ)) := by
  let : Fintype M.E := M.ground_finite.fintype
  exact matroidNullityOneOverlap_specialization (M.restrictSubtype M.E) e

end

end DaisyRips
