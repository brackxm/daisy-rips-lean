/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PointedOverlap
import DaisyRips.Matroid.FixedGirthMinimum
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open Finset Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A finite matroid with its ambient type and finiteness data. -/
structure FiniteMatroidComponent where
  groundType : Type u
  [finiteGroundType : Fintype groundType]
  matroid : Matroid groundType

attribute [instance] FiniteMatroidComponent.finiteGroundType

/-- A finite direct sum with specified component matroids. Its interpretation
uses the library's matroid sum on disjoint types. -/
inductive MatroidDirectSum where
  | empty
  | component (M : FiniteMatroidComponent.{u})
  | sum (L R : MatroidDirectSum)

namespace MatroidDirectSum

def groundType : MatroidDirectSum.{u} → Type u
  | .empty => PEmpty
  | .component M => M.groundType
  | .sum L R => L.groundType ⊕ R.groundType

instance finiteGroundType (D : MatroidDirectSum.{u}) : Fintype D.groundType :=
  match D with
  | .empty => inferInstanceAs (Fintype PEmpty)
  | .component M => M.finiteGroundType
  | .sum L R =>
    letI := L.finiteGroundType
    letI := R.finiteGroundType
    (inferInstance : Fintype (L.groundType ⊕ R.groundType))

def matroid : (D : MatroidDirectSum.{u}) → Matroid D.groundType
  | .empty => Matroid.emptyOn PEmpty
  | .component M => M.matroid
  | .sum L R => L.matroid.sum R.matroid

def components : MatroidDirectSum.{u} → Multiset FiniteMatroidComponent.{u}
  | .empty => 0
  | .component M => {M}
  | .sum L R => L.components + R.components

def componentTutte (M : FiniteMatroidComponent.{u}) : MvPolynomial Bool ℤ :=
  matroidTuttePolynomial M.matroid

theorem tutte_eq_prod_components (D : MatroidDirectSum.{u}) :
    matroidTuttePolynomial D.matroid = (D.components.map componentTutte).prod := by
  induction D with
  | empty => exact matroidTuttePolynomial_emptyOn (α := PEmpty.{u + 1})
  | component M =>
    change componentTutte M = (({M} : Multiset FiniteMatroidComponent).map componentTutte).prod
    rw [Multiset.map_singleton, Multiset.prod_singleton]
  | sum L R hL hR =>
    change matroidTuttePolynomial (L.matroid.sum R.matroid) = _
    rw [matroidTuttePolynomial_sum, hL, hR]
    simp [components]

/-- Two associated integral Tutte polynomials coincide. Their positive value at
$(2,2)$ fixes the sign of the unit. -/
theorem componentTutte_eq_of_associated (M N : FiniteMatroidComponent.{u})
    (h : Associated (componentTutte M) (componentTutte N)) :
    componentTutte M = componentTutte N := by
  obtain ⟨unit, hu⟩ := h
  obtain ⟨z, hz, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    (show IsUnit (unit : MvPolynomial Bool ℤ) from ⟨unit, rfl⟩)
  rw [he] at hu
  rcases Int.isUnit_iff.mp hz with rfl | rfl
  · simpa using hu
  · have hval := congrArg (MvPolynomial.eval fun _ : Bool => (2 : ℤ)) hu
    simp only [map_mul, MvPolynomial.eval_C, componentTutte,
      matroidTuttePolynomial_eval_two_two, mul_neg_one] at hval
    have hM : (0 : ℤ) < 2 ^ M.matroid.E.toFinset.card := by positivity
    have hN : (0 : ℤ) < 2 ^ N.matroid.E.toFinset.card := by positivity
    omega

/-- Uniqueness of the component-polynomial multiset for a direct sum
with irreducible component Tutte polynomials. -/
theorem rel_components_of_tutte_eq (D E : MatroidDirectSum.{u})
    (hD : ∀ M ∈ D.components, Irreducible (componentTutte M))
    (hE : ∀ N ∈ E.components, Irreducible (componentTutte N))
    (hT : matroidTuttePolynomial D.matroid = matroidTuttePolynomial E.matroid) :
    Multiset.Rel (fun M N => componentTutte M = componentTutte N) D.components E.components := by
  rw [tutte_eq_prod_components, tutte_eq_prod_components] at hT
  have hrel := UniqueFactorizationMonoid.factors_unique
    (f := D.components.map componentTutte) (g := E.components.map componentTutte)
    (fun p hp => by
      obtain ⟨M, hM, rfl⟩ := Multiset.mem_map.mp hp
      exact hD M hM)
    (fun p hp => by
      obtain ⟨N, hN, rfl⟩ := Multiset.mem_map.mp hp
      exact hE N hN)
    (hT ▸ Associated.refl _)
  have hrel' : Multiset.Rel (fun M N => Associated (componentTutte M) (componentTutte N))
      D.components E.components := Multiset.rel_map.mp hrel
  exact hrel'.mono (fun M _ N _ h => componentTutte_eq_of_associated M N h)

end MatroidDirectSum

/-- The nonnegative contribution from independent sets in the contraction.
The natural subtraction makes the empty set and singletons contribute zero. -/
def matroidDeletionContractionFaceIncrement {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  ∑ J ∈ (matroidIndependenceFamily M).toFinset, (J.card - 1)^2

private theorem twice_choose_two (n : ℕ) : n.choose 2 + n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.succ_sub_one]
    cases n with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one] at ih
      nlinarith only [ih]

private theorem faceWeight_insert (n : ℕ) :
    (n+1).choose 3 + n.choose 3 = n.choose 3 + (n-1).choose 3 + (n-1)^2 := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [Nat.choose_succ_succ (n+1) 2, Nat.choose_succ_succ n 2,
      Nat.choose_succ_succ n 1, Nat.choose_one_right]
    cases n with
    | zero => decide
    | succ n =>
      have h := twice_choose_two (n+1)
      simp only [Nat.add_sub_cancel] at h
      nlinarith only [h]

private theorem sum_ground_indep {α : Type*} [Fintype α] {β : Type*} [AddCommMonoid β]
    (M : Matroid α) (w : Finset α → β) :
    (∑ I ∈ M.E.toFinset.powerset, if M.Indep (I : Set α) then w I else 0) =
      ∑ I ∈ (matroidIndependenceFamily M).toFinset, w I := by
  rw [← Finset.sum_filter]
  congr 1
  ext I
  simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_toFinset, mem_matroidIndependenceFamily]
  exact ⟨And.right, fun h => ⟨by simpa using h.subset_ground, h⟩⟩

private theorem matroidFaceSizeSphereCount_delete_contraction {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    faceSizeSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily (M ＼ {e})) +
      faceSizeSphereCount (matroidIndependenceFamily (M ／ {e})) +
      matroidDeletionContractionFaceIncrement (M ／ {e}) := by
  let _ : DecidableEq α := Classical.decEq α
  unfold faceSizeSphereCount matroidDeletionContractionFaceIncrement
  simp_rw [← sum_ground_indep]
  rw [matroidSum_ground_delete_insert M he.mem_ground, matroidContractElem_groundFinset,
    ← matroidDeleteElem_groundFinset]
  conv_rhs => rw [add_assoc, ← Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro I hI
    have heI : e ∉ I := fun h => by
      have hs := Set.mem_toFinset.mp (Finset.mem_powerset.mp hI h)
      simp at hs
    simp [heI]
  · apply Finset.sum_congr rfl
    intro I hI
    have heI : e ∉ I := fun h => by
      have hs := Set.mem_toFinset.mp (Finset.mem_powerset.mp hI h)
      simp at hs
    simp only [Finset.coe_insert, he.contractElem_indep_iff, Finset.mem_coe, heI, not_false_eq_true,
      true_and]
    split_ifs
    · rw [Finset.card_insert_of_notMem heI, Nat.add_sub_cancel]
      exact faceWeight_insert I.card
    · simp

private theorem coeff_taylor_one_nsmul_X_pow (a m k : ℕ) :
    (taylor (1 : ℕ) (a • (X : Polynomial ℕ)^m)).coeff k = a * m.choose k := by
  rw [map_nsmul, taylor_X_pow, C_1, add_comm X 1, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_one_add_X_pow]
  rfl

/-- The Taylor coefficient of degree three of R at one is exactly the
circuit correction in the sphere-count theorem. -/
theorem matroidCircuitTaylorCoeff_three_eq_correction {α : Type*} [Fintype α] (M : Matroid α) :
    (taylor (1 : ℕ) (matroidCircuitPolynomial M)).coeff 3 = matroidCircuitCorrection M := by
  rw [matroidCircuitPolynomial, map_sum, Polynomial.finsetSum_coeff, matroidCircuitCorrection]
  apply Finset.sum_congr rfl
  intro C _
  rw [coeff_taylor_one_nsmul_X_pow, mul_comm]

/-- The sphere count is the face term plus the third circuit Taylor coefficient. -/
theorem matroidSphereCount_eq_faces_add_circuitTaylor {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily M) +
        (taylor (1 : ℕ) (matroidCircuitPolynomial M)).coeff 3 := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula, matroidCircuitTaylorCoeff_three_eq_correction]
  rfl

namespace MatroidDirectSum

private abbrev DirectSumInvariant :=
  Polynomial ℚ × DualNumber (MvPolynomial Bool ℕ)

private def weightedFaceSum {α : Type*} [Fintype α] (M : Matroid α) : MvPolynomial Bool ℕ :=
  ∑ A ∈ (matroidIndependenceFamily M).toFinset,
    (MvPolynomial.X false * (1 + MvPolynomial.X true)) ^ A.card

private def invariant {α : Type*} [Fintype α] (M : Matroid α) : DirectSumInvariant :=
  (faceEnumerator (matroidIndependenceFamily M),
    TrivSqZeroExt.inl (weightedFaceSum M) + TrivSqZeroExt.inr (matroidNullityOneProfile M))

private theorem invariant_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) : invariant (M.sum N) = invariant M * invariant N := by
  apply Prod.ext
  · exact matroidFaceEnumerator_sum M N
  · apply TrivSqZeroExt.ext
    · simpa [invariant, weightedFaceSum] using
        matroidWeightedIndependentSum_sum M N
          (MvPolynomial.X false * (1 + MvPolynomial.X true) : MvPolynomial Bool ℕ)
    · simpa [invariant, weightedFaceSum, add_comm, mul_comm] using matroidNullityOneProfile_sum M N

private def naturalFaceEnumerator {α : Type*} [Fintype α] (M : Matroid α) : Polynomial ℕ :=
  ∑ S ∈ (matroidIndependenceFamily M).toFinset, X ^ S.card

private theorem naturalFaceEnumerator_map {α : Type*} [Fintype α] (M : Matroid α) :
    (naturalFaceEnumerator M).map (Nat.castRingHom ℚ) = faceEnumerator (matroidIndependenceFamily M) := by
  simp [naturalFaceEnumerator, faceEnumerator, Polynomial.map_sum]

private theorem weightedFaceSum_eq_of_faceEnumerator_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β}
    (h : faceEnumerator (matroidIndependenceFamily M) = faceEnumerator (matroidIndependenceFamily N)) :
    weightedFaceSum M = weightedFaceSum N := by
  have he : naturalFaceEnumerator M = naturalFaceEnumerator N :=
    Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
      ((naturalFaceEnumerator_map M).trans (h.trans (naturalFaceEnumerator_map N).symm))
  simpa [naturalFaceEnumerator, weightedFaceSum] using congrArg
    (Polynomial.eval₂RingHom (Nat.castRingHom (MvPolynomial Bool ℕ))
      (MvPolynomial.X false * (1 + MvPolynomial.X true))) he

private theorem invariant_eq_of_faceEnumerator_profile_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β}
    (hI : faceEnumerator (matroidIndependenceFamily M) = faceEnumerator (matroidIndependenceFamily N))
    (hΞ : matroidNullityOneProfile M = matroidNullityOneProfile N) :
    invariant M = invariant N := by
  simp [invariant, hI, hΞ, weightedFaceSum_eq_of_faceEnumerator_eq hI]

private theorem invariant_eq_prod_components (D : MatroidDirectSum.{u}) :
    invariant D.matroid = (D.components.map (fun M => invariant M.matroid)).prod := by
  induction D with
  | empty =>
    change invariant (Matroid.emptyOn PEmpty.{u + 1}) = 1
    have hF : (matroidIndependenceFamily (Matroid.emptyOn PEmpty.{u + 1})).toFinset = {∅} := by
      ext S
      simp
    have hP : matroidNullityOneProfile (Matroid.emptyOn PEmpty.{u + 1}) = 0 := by
      apply Finset.sum_eq_zero
      intro B _
      rw [Subsingleton.elim B (∅ : Finset PEmpty.{u + 1})]
      simp [matroidNullityOneProfileTerm, mem_matroidNullityOneFinsets]
    simp [invariant, weightedFaceSum, faceEnumerator, hF, hP]
  | component M =>
    change invariant M.matroid =
      (({M} : Multiset FiniteMatroidComponent).map (fun N => invariant N.matroid)).prod
    rw [Multiset.map_singleton, Multiset.prod_singleton]
  | sum L R hL hR =>
    change invariant (L.matroid.sum R.matroid) = _
    rw [invariant_sum, hL, hR]
    simp [components]

/-- Sufficiency on a class of irreducible components passes to all finite
direct sums of that class. Irreducibility is the input supplied for connected
matroids by the theorem of Merino, de Mier, and Noy. -/
theorem invariants_eq_of_tutte_eq (D E : MatroidDirectSum.{u})
    (hD : ∀ M ∈ D.components, Irreducible (componentTutte M))
    (hE : ∀ N ∈ E.components, Irreducible (componentTutte N))
    (hdet : ∀ M ∈ D.components, ∀ N ∈ E.components, componentTutte M = componentTutte N →
      faceEnumerator (matroidIndependenceFamily M.matroid) =
        faceEnumerator (matroidIndependenceFamily N.matroid) ∧
      matroidNullityOneProfile M.matroid = matroidNullityOneProfile N.matroid)
    (hT : matroidTuttePolynomial D.matroid = matroidTuttePolynomial E.matroid) :
    faceEnumerator (matroidIndependenceFamily D.matroid) =
        faceEnumerator (matroidIndependenceFamily E.matroid) ∧
      matroidNullityOneProfile D.matroid = matroidNullityOneProfile E.matroid ∧
      matroidCircuitPolynomial D.matroid = matroidCircuitPolynomial E.matroid := by
  have hmatch := rel_components_of_tutte_eq D E hD hE hT
  have hmatch' := hmatch.mono fun M hM N hN h =>
    invariant_eq_of_faceEnumerator_profile_eq (hdet M hM N hN h).1 (hdet M hM N hN h).2
  have hm := Multiset.rel_eq.mp (Multiset.rel_map.mpr hmatch')
  have he : invariant D.matroid = invariant E.matroid := by
    rw [invariant_eq_prod_components, invariant_eq_prod_components, hm]
  have hΞ : matroidNullityOneProfile D.matroid = matroidNullityOneProfile E.matroid := by
    simpa [invariant] using congrArg (fun x : DirectSumInvariant => x.2.snd) he
  exact ⟨congrArg Prod.fst he, hΞ, matroidCircuitPolynomial_eq_of_profile_eq hΞ⟩

/-- The invariants recovered from the connected-factor data also determine the
scale-two sphere count of the actual direct sum. -/
theorem sphereCount_eq_of_invariants_eq {D E : MatroidDirectSum.{u}}
    [LinearOrder D.groundType] [LinearOrder E.groundType]
    (hI : faceEnumerator (matroidIndependenceFamily D.matroid) =
      faceEnumerator (matroidIndependenceFamily E.matroid))
    (hR : matroidCircuitPolynomial D.matroid = matroidCircuitPolynomial E.matroid) :
    explicitGlobalSphereCount (matroidIndependenceFamily D.matroid) =
      explicitGlobalSphereCount (matroidIndependenceFamily E.matroid) := by
  have hface (F : MatroidDirectSum) [LinearOrder F.groundType] :
      (faceSizeSphereCount (matroidIndependenceFamily F.matroid) : ℚ) =
        faceSpherePolynomialValue (faceEnumerator (matroidIndependenceFamily F.matroid)) :=
    faceSizeSphereCount_eq_faceSpherePolynomialValue (by simp)
  have he := (hface D).trans ((congrArg faceSpherePolynomialValue hI).trans (hface E).symm)
  have hface' : faceSizeSphereCount (matroidIndependenceFamily D.matroid) =
      faceSizeSphereCount (matroidIndependenceFamily E.matroid) := by exact_mod_cast he
  rw [matroidSphereCount_eq_faces_add_circuitTaylor, matroidSphereCount_eq_faces_add_circuitTaylor,
    hface', hR]

end MatroidDirectSum

/-- The circuit contribution to the deletion–contraction defect. -/
def matroidDeletionContractionCircuitIncrement {α : Type*}
    [Fintype α] (M : Matroid α) (e : α) : ℕ :=
  ∑ C ∈ (matroidCircuitFinsets M).filter (e ∈ ·),
    (C.card - 2).choose 2 * matroidCircuitContractionCount M C

private theorem pointedTaylor_eq_increment {α : Type*} [Fintype α] (M : Matroid α) (e : α) :
    (taylor (1 : ℕ) (matroidPointedCircuitPolynomial M e)).coeff 2 =
      matroidDeletionContractionCircuitIncrement M e := by
  rw [matroidPointedCircuitPolynomial, matroidDeletionContractionCircuitIncrement,
    map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro C _
  rw [coeff_taylor_one_nsmul_X_pow, mul_comm]

private theorem circuitTaylor_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    (taylor (1 : ℕ) (matroidCircuitPolynomial M)).coeff 3 =
      (taylor (1 : ℕ) (matroidCircuitPolynomial (M ＼ {e}))).coeff 3 +
      (taylor (1 : ℕ) (matroidCircuitPolynomial (M ／ {e}))).coeff 3 +
      matroidDeletionContractionCircuitIncrement M e := by
  rw [matroidCircuitPolynomial_delete_contraction M he,
    matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed M he]
  simp only [map_add, Polynomial.coeff_add, taylor_mul, taylor_X, C_1, add_mul, one_mul,
    show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul]
  rw [pointedTaylor_eq_increment]
  omega

/-- The nonnegative deletion–contraction correction for the circuit term alone. -/
theorem matroidCircuitCorrection_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    matroidCircuitCorrection M = matroidCircuitCorrection (M ＼ {e}) +
      matroidCircuitCorrection (M ／ {e}) + matroidDeletionContractionCircuitIncrement M e := by
  simp only [← matroidCircuitTaylorCoeff_three_eq_correction]
  exact circuitTaylor_delete_contraction M he

private theorem cast_taylorCoeff_eq_iterate_derivative (p : Polynomial ℕ) (k : ℕ) :
    ((taylor (1 : ℕ) p).coeff k : ℚ) =
      ((derivative^[k]) (p.map (Nat.castRingHom ℚ))).eval 1 / k.factorial := by
  change (Nat.castRingHom ℚ) ((taylor (1 : ℕ) p).coeff k) = _
  rw [← Polynomial.coeff_map, Polynomial.map_taylor, map_one, Polynomial.taylor_coeff,
    ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul]
  apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k)).2
  exact mul_comm _ _

/-- The circuit contribution to the count is the normalized third derivative
of the circuit polynomial at one. -/
theorem matroidCircuitCorrection_eq_third_derivative_eval_one {α : Type*} [Fintype α]
    (M : Matroid α) :
    (matroidCircuitCorrection M : ℚ) =
      ((matroidCircuitPolynomial M).map (Nat.castRingHom ℚ)).derivative.derivative.derivative.eval 1 / 6 := by
  rw [← matroidCircuitTaylorCoeff_three_eq_correction, cast_taylorCoeff_eq_iterate_derivative]
  rfl

/-- The pointed circuit increment is half the difference between the
second derivatives of the contracted circuit polynomial and the overlap. -/
theorem matroidDeletionContractionCircuitIncrement_eq_second_derivatives {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    (matroidDeletionContractionCircuitIncrement M e : ℚ) =
      (((matroidCircuitPolynomial (M ／ {e})).map (Nat.castRingHom ℚ)).derivative.derivative.eval 1 -
        ((matroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℚ)).derivative.derivative.eval 1) / 2 := by
  have h := congrArg (fun p : Polynomial ℕ => ((taylor (1 : ℕ) p).coeff 2 : ℚ))
    (matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed M he)
  simp only [map_add, Polynomial.coeff_add, Nat.cast_add] at h
  rw [pointedTaylor_eq_increment] at h
  simp only [cast_taylorCoeff_eq_iterate_derivative] at h
  change ((matroidCircuitPolynomial (M ／ {e})).map (Nat.castRingHom ℚ)).derivative.derivative.eval 1 / 2 =
    ((matroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℚ)).derivative.derivative.eval 1 / 2 +
      (matroidDeletionContractionCircuitIncrement M e : ℚ) at h
  linarith only [h]

/-- The circuit term satisfies the deletion–contraction recurrence written in
terms of second derivatives at one. -/
theorem matroidCircuitCorrection_delete_contraction_derivatives {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    (matroidCircuitCorrection M : ℚ) =
      (matroidCircuitCorrection (M ＼ {e}) : ℚ) + (matroidCircuitCorrection (M ／ {e}) : ℚ) +
      (((matroidCircuitPolynomial (M ／ {e})).map (Nat.castRingHom ℚ)).derivative.derivative.eval 1 -
        ((matroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℚ)).derivative.derivative.eval 1) / 2 := by
  rw [matroidCircuitCorrection_delete_contraction M he, Nat.cast_add, Nat.cast_add,
    matroidDeletionContractionCircuitIncrement_eq_second_derivatives M he]

/-- For a nonloop, the sphere count is the sum of the two minor counts
and two nonnegative corrections from independent sets and pointed circuits. -/
theorem matroidSphereCount_delete_contraction {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily (M ＼ {e})) +
      explicitGlobalSphereCount (matroidIndependenceFamily (M ／ {e})) +
      matroidDeletionContractionFaceIncrement (M ／ {e}) +
      matroidDeletionContractionCircuitIncrement M e := by
  simp only [matroidSphereCount_eq_faces_add_circuitTaylor]
  rw [matroidFaceSizeSphereCount_delete_contraction M he, circuitTaylor_delete_contraction M he]
  ac_rfl

theorem matroidSphereCount_delete_loop {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) {e : α} (he : M.IsLoop e) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily (M ＼ {e})) := by
  congr 1
  ext I
  simp only [mem_matroidIndependenceFamily, Matroid.deleteElem_indep_iff]
  exact ⟨fun h => ⟨h, fun hmem => (h.isNonloop_of_mem hmem).not_isLoop he⟩, And.left⟩

theorem matroidSphereCount_delete_coloop {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) {e : α} (he : M.IsColoop e) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      2 * explicitGlobalSphereCount (matroidIndependenceFamily (M ／ {e})) +
        matroidDeletionContractionFaceIncrement (M ／ {e}) := by
  have hc : matroidDeletionContractionCircuitIncrement M e = 0 := by
    unfold matroidDeletionContractionCircuitIncrement
    apply Finset.sum_eq_zero
    intro C hC
    simp only [Finset.mem_filter] at hC
    obtain ⟨hC, hem⟩ := hC
    exact (Set.disjoint_left.mp ((mem_matroidCircuitFinsets M C).mp hC).disjoint_coloops hem he).elim
  rw [matroidSphereCount_delete_contraction M he.isNonloop,
    ← M.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he), hc, add_zero, two_mul]

theorem matroidSphereCount_delete_contraction_le {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    explicitGlobalSphereCount (matroidIndependenceFamily (M ＼ {e})) +
      explicitGlobalSphereCount (matroidIndependenceFamily (M ／ {e})) ≤
        explicitGlobalSphereCount (matroidIndependenceFamily M) := by
  rw [matroidSphereCount_delete_contraction M he]
  omega

theorem matroidSphereCount_delete_contraction_eq_iff {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily (M ＼ {e})) +
      explicitGlobalSphereCount (matroidIndependenceFamily (M ／ {e})) ↔ M.eRank.toNat ≤ 2 := by
  have hrec := matroidSphereCount_delete_contraction M he
  constructor
  · intro h
    by_contra! hr
    let N := M ／ {e}
    have hs := matroidRank_contractElem_add_singleton M e he.mem_ground
    rw [matroidFinsetRank_singleton_of_isNonloop M e he] at hs
    obtain ⟨B, hB⟩ := N.exists_isBase
    have hcard : B.toFinset.card = N.eRank.toNat := by
      simpa [Set.encard_eq_coe_toFinset_card] using congrArg ENat.toNat hB.encard_eq_eRank
    have hsmall : 2 ≤ B.toFinset.card := by
      change N.eRank.toNat + 1 = M.eRank.toNat at hs
      omega
    have hpos : 0 < matroidDeletionContractionFaceIncrement N := by
      unfold matroidDeletionContractionFaceIncrement
      have hmem : B.toFinset ∈ (matroidIndependenceFamily N).toFinset := by
        simpa using hB.indep
      have hlo := Finset.single_le_sum (f := fun J : Finset α => (J.card-1)^2)
        (fun _ _ => Nat.zero_le _) hmem
      exact lt_of_lt_of_le (pow_pos (by omega) _) hlo
    change 0 < matroidDeletionContractionFaceIncrement (M ／ {e}) at hpos
    omega
  · intro hr
    have hz := matroidSphereCount_eq_zero_of_rank_lt_three M (by omega)
    omega


/-- The nonnegative face correction is a combination of the first two
derivatives and the value of the independence polynomial. -/
theorem matroidDeletionContractionFaceIncrement_eq_derivatives {α : Type*} [Fintype α]
    (M : Matroid α) :
    let I := faceEnumerator (matroidIndependenceFamily M)
    (matroidDeletionContractionFaceIncrement M : ℚ) =
      I.derivative.derivative.eval 1 - I.derivative.eval 1 + I.eval 1 - 1 := by
  let D := (matroidIndependenceFamily M).toFinset
  have he : (∅ : Finset α) ∈ D := by simp [D]
  have hzero : (∑ J ∈ D, if J.card = 0 then (1 : ℚ) else 0) = 1 := by
    simp [Finset.card_eq_zero, he]
  have hweight (k : ℕ) :
      (((k-1)^2 : ℕ) : ℚ) = (k.descFactorial 2 : ℚ) - k + 1 -
        (if k = 0 then 1 else 0) := by
    cases k with
    | zero => norm_num
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.descFactorial_succ _ 1, Nat.descFactorial_one,
        Nat.succ_ne_zero, ite_false, Nat.cast_pow, Nat.cast_mul, Nat.cast_succ]
      ring
  dsimp only
  rw [faceEnumerator_second_derivative_eval_one, faceEnumerator_derivative_eval_one,
    faceEnumerator_eval_one, matroidDeletionContractionFaceIncrement, Nat.cast_sum]
  change (∑ J ∈ D, (((J.card-1)^2 : ℕ) : ℚ)) = _
  simp_rw [hweight]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [hzero]

theorem matroidDeletionContractionCircuitIncrement_eq_tutte_eval {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) :
    (matroidDeletionContractionCircuitIncrement M e : ℤ) =
      ∑ C ∈ (matroidCircuitFinsets M).filter (e ∈ ·), ((C.card - 2).choose 2 : ℤ) *
        MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
          (matroidTuttePolynomial (M ／ M.closure (C : Set α))) := by
  simp only [matroidDeletionContractionCircuitIncrement, Nat.cast_sum, Nat.cast_mul,
    matroidCircuitContractionCount_eq_tutte_eval]

/-- The full sphere-count recurrence with the face derivatives and the
pointed Tutte weights written explicitly. -/
theorem matroidSphereCount_delete_contraction_derivatives_tutte {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    let N := M ／ {e}
    let I := faceEnumerator (matroidIndependenceFamily N)
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily (M ＼ {e})) : ℚ) +
      (explicitGlobalSphereCount (matroidIndependenceFamily N) : ℚ) +
      (I.derivative.derivative.eval 1 - I.derivative.eval 1 + I.eval 1 - 1) +
      ∑ C ∈ (matroidCircuitFinsets M).filter (e ∈ ·), ((C.card - 2).choose 2 : ℚ) *
        (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
          (matroidTuttePolynomial (M ／ M.closure (C : Set α))) : ℚ) := by
  have hCircuit := congrArg (fun a : ℤ => (a : ℚ))
    (matroidDeletionContractionCircuitIncrement_eq_tutte_eval M e)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hCircuit
  dsimp only
  rw [matroidSphereCount_delete_contraction M he, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    matroidDeletionContractionFaceIncrement_eq_derivatives, hCircuit]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter]

end

end DaisyRips
