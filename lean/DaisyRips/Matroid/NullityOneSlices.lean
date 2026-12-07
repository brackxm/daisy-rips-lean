/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SphereDeletionContraction
import DaisyRips.Matroid.RankThreeTutte

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The coefficient of u^m v^j in the nullity-one profile. -/
def matroidNullityOneProfileCoeff {α : Type*} [Fintype α] (M : Matroid α) (m j : ℕ) : ℕ :=
  (matroidNullityOneProfile M).coeff (Finsupp.single false m + Finsupp.single true j)

private def profileCorrection (n : ℕ) : MvPolynomial Bool ℕ →+ ℤ where
  toFun P := ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range 4,
    (P.coeff (Finsupp.single false m + Finsupp.single true j) : ℤ) * matroidNullityOnePairWeight m j
  map_zero' := by simp
  map_add' P Q := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- The four slice weights are given by signed binomial coefficients. -/
theorem matroidNullityOnePairWeight_eq (m j : ℕ) :
    matroidNullityOnePairWeight m j =
      if j ≤ 3 then (-1 : ℤ)^j * ((m - 1 - j).choose (3 - j) : ℤ) else 0 := by
  unfold matroidNullityOnePairWeight
  have he : (-Polynomial.X : Polynomial ℤ) = Polynomial.X * (-1) := by simp
  have hc : (-1 : Polynomial ℤ)^j = Polynomial.C ((-1 : ℤ)^j) := by simp
  rw [he, mul_pow, mul_assoc, Polynomial.coeff_X_pow_mul', hc, Polynomial.coeff_C_mul,
    Polynomial.coeff_one_add_X_pow]

private theorem profileCorrection_apply_monomial (n m j : ℕ) (hm : m ≤ n) :
    profileCorrection n (MvPolynomial.X false ^ m * MvPolynomial.X true ^ j) =
      matroidNullityOnePairWeight m j := by
  have he (a b : ℕ) :
      Finsupp.single false m + Finsupp.single true j =
        Finsupp.single false a + Finsupp.single true b ↔ m = a ∧ j = b := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    · simpa using congrArg (fun d : Bool →₀ ℕ => d false) h
    · simpa using congrArg (fun d : Bool →₀ ℕ => d true) h
  have hr : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  change (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range 4, _) = _
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, he, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, hr,
    ite_true]
  by_cases hj : j < 4
  · simp [hj]
  · simp [hj, matroidNullityOnePairWeight_eq, show ¬ j ≤ 3 by omega]

private theorem specialize_pair_monomial (m j : ℕ) (h : j < m) :
    LaurentPolynomial.T (-1) * matroidNullityOneLaurentSpecialization
        (MvPolynomial.X false ^ m * MvPolynomial.X true ^ j) =
      Polynomial.toLaurent ((1 - Polynomial.X)^j * Polynomial.X^(m - 1 - j) : Polynomial ℤ) := by
  have hv : (LaurentPolynomial.T (-1) - 1 : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-1) * (1 - LaurentPolynomial.T 1) := by
    rw [mul_sub, mul_one, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  simp only [matroidNullityOneLaurentSpecialization, map_mul, map_pow, map_sub, map_one,
    MvPolynomial.eval₂Hom_X', Bool.false_eq_true, ite_false, ite_true, Polynomial.toLaurent_X]
  rw [hv, mul_pow]
  have he : (-1 : ℤ) + (m : ℤ) * 1 + (j : ℤ) * (-1) = ((m - 1 - j : ℕ) : ℤ) * 1 := by
    push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show j ≤ m - 1 by omega)]
    ring
  calc
    _ = ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) *
          LaurentPolynomial.T 1 ^ m * LaurentPolynomial.T (-1) ^ j) *
        (1 - LaurentPolynomial.T 1) ^ j := by ring
    _ = _ := by
      rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, he, mul_comm]

private theorem matroidCircuitPolynomial_eq_sum_profile_pairs {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidCircuitPolynomial M).map (Nat.castRingHom ℤ) =
      ∑ B ∈ matroidNullityOneFinsets M,
        ∑ A ∈ B.powerset.filter (fun A => A ∈ matroidNullityOneFinsets M),
          ((1 - Polynomial.X)^(B.card - A.card) * Polynomial.X^(A.card - 1) : Polynomial ℤ) := by
  apply Polynomial.toLaurent_injective
  have hs := congrArg (fun p : LaurentPolynomial ℤ => LaurentPolynomial.T (-1) * p)
    (matroidNullityOneProfile_specialization M)
  simp only [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul] at hs
  rw [← hs, matroidNullityOneProfile_eq_sum_pairs, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.mul_sum, map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro A hA
  have hAB := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  have hpos : 0 < A.card := by
    have hn := (mem_matroidNullityOneFinsets M A).mp (Finset.mem_filter.mp hA).2
    omega
  have hj : B.card - A.card < B.card := by omega
  rw [specialize_pair_monomial _ _ hj, show B.card - 1 - (B.card - A.card) = A.card - 1 by omega]

/-- The circuit contribution to the sphere count uses only the first four
v-coefficient slices of the nullity-one profile. -/
theorem matroidCircuitTaylor_eq_four_nullityOneSlices {α : Type*} [Fintype α] (M : Matroid α) :
    (((Polynomial.taylor (1 : ℕ) (matroidCircuitPolynomial M)).coeff 3 : ℕ) : ℤ) =
      ∑ m ∈ Finset.range (M.E.toFinset.card + 1), ∑ j ∈ Finset.range 4,
        (matroidNullityOneProfileCoeff M m j : ℤ) * matroidNullityOnePairWeight m j := by
  change _ = profileCorrection M.E.toFinset.card (matroidNullityOneProfile M)
  have ha := congrArg (fun p : Polynomial ℤ => (p.taylor 1).coeff 3)
    (matroidCircuitPolynomial_eq_sum_profile_pairs M)
  have hcast : ((matroidCircuitPolynomial M).map (Nat.castRingHom ℤ)).taylor 1 =
      ((matroidCircuitPolynomial M).taylor 1).map (Nat.castRingHom ℤ) := by simp
  rw [hcast, Polynomial.coeff_map] at ha
  change (((Polynomial.taylor (1 : ℕ) (matroidCircuitPolynomial M)).coeff 3 : ℕ) : ℤ) = _ at ha
  rw [ha, matroidNullityOneProfile_eq_sum_pairs]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro B hB
  have hcard := Finset.card_le_card ((mem_matroidNullityOneFinsets M B).mp hB).1
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro A hA
  have hAB := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  rw [profileCorrection_apply_monomial _ _ _ hcard, matroidNullityOnePairWeight]
  rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_pow, map_sub,
    Polynomial.taylor_one, Polynomial.taylor_X, Polynomial.C_1,
    show (1 - (Polynomial.X + 1) : Polynomial ℤ) = -Polynomial.X by ring,
    add_comm Polynomial.X 1, show B.card - 1 - (B.card - A.card) = A.card - 1 by omega]

private theorem matroidRank_le_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    M.eRank.toNat ≤ N.eRank.toNat := by
  let r := M.eRank.toNat
  have he : matroidTutteShiftedCoeff M r 0 = matroidTutteShiftedCoeff N r 0 :=
    congrArg (fun P => (MvPolynomial.eval₂Hom MvPolynomial.C (fun b => MvPolynomial.X b + 1) P).coeff
      (Finsupp.single false r + Finsupp.single true 0)) h
  have hp : 0 < matroidTutteShiftedCoeff M r 0 := by
    rw [matroidTutteShiftedCoeff_eq_card]
    have hn : (M.E.toFinset.powerset.filter fun S =>
        M.eRank.toNat - matroidFinsetRank M S = r ∧ S.card - matroidFinsetRank M S = 0).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp [r, matroidFinsetRank]⟩⟩
    exact_mod_cast Finset.card_pos.mpr hn
  by_contra! hlt
  have hz : matroidTutteShiftedCoeff N r 0 = 0 := by
    rw [matroidTutteShiftedCoeff_eq_card]
    have hn : (N.E.toFinset.powerset.filter fun S =>
        N.eRank.toNat - matroidFinsetRank N S = r ∧ S.card - matroidFinsetRank N S = 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hh := (Finset.mem_filter.mp hS).2.1
      have hle : N.eRank.toNat - matroidFinsetRank N S ≤ N.eRank.toNat := Nat.sub_le _ _
      rw [hh] at hle
      exact (not_le_of_gt hlt) hle
    simp [hn]
  rw [he, hz] at hp
  exact (lt_irrefl _ hp)

/-- Equal ordinary Tutte polynomials determine equal finite ranks. -/
theorem matroidRank_eq_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    M.eRank.toNat = N.eRank.toNat :=
  (matroidRank_le_of_tutte_eq M N h).antisymm (matroidRank_le_of_tutte_eq N M h.symm)

/-- The ordinary Tutte polynomial determines the size of the actual ground. -/
theorem matroidGroundCard_eq_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    M.E.toFinset.card = N.E.toFinset.card := by
  have he := congrArg (MvPolynomial.eval (fun _ => (2 : ℤ))) h
  rw [matroidTuttePolynomial_eval_two_two, matroidTuttePolynomial_eval_two_two] at he
  exact (pow_right_injective₀ (show (0 : ℤ) < 2 by decide) (by decide)) he

theorem matroidTutteShiftedCoeff_eq_independentLayerCount {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) (hk : k ≤ M.eRank.toNat) :
    matroidTutteShiftedCoeff M (M.eRank.toNat - k) 0 = (matroidIndependentLayerCount M k : ℤ) := by
  rw [matroidTutteShiftedCoeff_eq_card, matroidIndependentLayerCount]
  congr 2
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidIndependentLayerFinsets]
  have hr := matroidFinsetRank_le_rank M A
  have hc := matroidFinsetRank_le_card M A
  constructor
  · intro h
    have hi : matroidFinsetRank M A = A.card := by omega
    exact ⟨(matroidFinsetRank_eq_card_iff M A).mp hi, by omega⟩
  · rintro ⟨hind, hcard⟩
    have he := (matroidFinsetRank_eq_card_iff M A).mpr hind
    refine ⟨?_, by omega⟩
    simpa using hind.subset_ground

private theorem matroidFaceSizeSphereCount_eq_sum_layers {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) : faceSizeSphereCount (matroidIndependenceFamily M) =
      ∑ k ∈ Finset.range (M.eRank.toNat + 1),
        matroidIndependentLayerCount M k * (k.choose 3 + (k - 1).choose 3) := by
  let w (k : ℕ) := k.choose 3 + (k - 1).choose 3
  have hm : ∀ A ∈ (matroidIndependenceFamily M).toFinset,
      A.card ∈ Finset.range (M.eRank.toNat + 1) := by
    intro A hA
    have hI : A ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hA
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (matroidIndep_card_le_rank M A hI))
  change (∑ A ∈ (matroidIndependenceFamily M).toFinset, w A.card) =
    ∑ k ∈ Finset.range (M.eRank.toNat + 1), matroidIndependentLayerCount M k * w k
  rw [← Finset.sum_fiberwise_of_maps_to' hm w]
  simp [matroidIndependentLayerCount, matroidIndependentLayerFinsets]

private theorem matroidFaceSizeSphereCount_eq_of_tutte_eq {α β : Type*}
    [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β) (h : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    faceSizeSphereCount (matroidIndependenceFamily M) =
      faceSizeSphereCount (matroidIndependenceFamily N) := by
  have hr := matroidRank_eq_of_tutte_eq M N h
  rw [matroidFaceSizeSphereCount_eq_sum_layers, matroidFaceSizeSphereCount_eq_sum_layers, ← hr]
  apply Finset.sum_congr rfl
  intro k hk
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he : matroidTutteShiftedCoeff M (M.eRank.toNat - k) 0 =
      matroidTutteShiftedCoeff N (N.eRank.toNat - k) 0 := by
    rw [← hr]
    exact congrArg (fun P => (MvPolynomial.eval₂Hom MvPolynomial.C (fun b => MvPolynomial.X b + 1) P).coeff
      (Finsupp.single false (M.eRank.toNat - k) + Finsupp.single true 0)) h
  rw [matroidTutteShiftedCoeff_eq_independentLayerCount M k hle,
    matroidTutteShiftedCoeff_eq_independentLayerCount N k (hr ▸ hle)] at he
  rw [Int.ofNat_inj.mp he]

/-- The ordinary Tutte polynomial together with the four v-slices of Xi
determines the scale-two sphere count. -/
theorem matroidSphereCount_eq_of_tutte_and_four_nullityOneSlices_eq
    {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β) (hT : matroidTuttePolynomial M = matroidTuttePolynomial N)
    (hΞ : ∀ m j : ℕ, j < 4 → matroidNullityOneProfileCoeff M m j = matroidNullityOneProfileCoeff N m j) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily N) := by
  have hcard := matroidGroundCard_eq_of_tutte_eq M N hT
  rw [matroidSphereCount_eq_faces_add_circuitTaylor, matroidSphereCount_eq_faces_add_circuitTaylor,
    matroidFaceSizeSphereCount_eq_of_tutte_eq M N hT]
  congr 1
  apply Int.ofNat_inj.mp
  rw [matroidCircuitTaylor_eq_four_nullityOneSlices, matroidCircuitTaylor_eq_four_nullityOneSlices, hcard]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j hj
  rw [hΞ m j (Finset.mem_range.mp hj)]

end
end DaisyRips
