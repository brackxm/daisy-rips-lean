/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.NullityOneProfile
import Mathlib.Algebra.Polynomial.Laurent

/-! The second chain Whitney specialization in two Laurent variables. -/

open Finset MvPolynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Arrange the two nullity variables on the outside so that their coefficient
is a polynomial in the two corank variables. -/
private def chainNullityVariables :
    MvPolynomial (Bool × Bool) ℤ →+* MvPolynomial Bool (MvPolynomial Bool ℤ) :=
  eval₂Hom (C.comp C) (fun d => if d.2 then X d.1 else C (X d.1))

/-- The coefficient of the product of the two nullity variables in the
second chain Whitney polynomial. -/
def matroidSecondChainWhitneyNullitySlice {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial Bool ℤ :=
  (chainNullityVariables (matroidSecondChainWhitney M)).coeff
    (Finsupp.single false 1 + Finsupp.single true 1)

private theorem chainNullityVariables_monomial (p q i j : ℕ) :
    chainNullityVariables (monomial
      (Finsupp.single (false, false) p + Finsupp.single (false, true) i +
        Finsupp.single (true, false) q + Finsupp.single (true, true) j) 1) =
      C ((X false : MvPolynomial Bool ℤ) ^ p * X true ^ q) * (X false ^ i * X true ^ j) := by
  have hm : monomial
      (Finsupp.single (false, false) p + Finsupp.single (false, true) i +
        Finsupp.single (true, false) q + Finsupp.single (true, true) j) (1 : ℤ) =
      X (false, false) ^ p * X (false, true) ^ i * X (true, false) ^ q * X (true, true) ^ j := by
    simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [hm]
  simp only [map_mul, map_pow, chainNullityVariables, eval₂Hom_X', Bool.false_eq_true, ite_true, ite_false]
  ac_rfl

theorem matroidSecondChainWhitneyNullitySlice_eq_sum_pairs {α : Type*} [Fintype α]
    (M : Matroid α) :
    matroidSecondChainWhitneyNullitySlice M =
      ∑ B ∈ matroidNullityOneFinsets M, ∑ A ∈ B.powerset.filter (· ∈ matroidNullityOneFinsets M),
        X false ^ (M.eRank.toNat - matroidFinsetRank M A) *
          X true ^ (M.eRank.toNat - matroidFinsetRank M B) := by
  let d : Bool →₀ ℕ := Finsupp.single false 1 + Finsupp.single true 1
  have he (i j : ℕ) : Finsupp.single false i + Finsupp.single true j = d ↔ i = 1 ∧ j = 1 := by
    constructor
    · intro h
      exact ⟨by simpa [d] using congrArg (fun e : Bool →₀ ℕ => e false) h,
        by simpa [d] using congrArg (fun e : Bool →₀ ℕ => e true) h⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have hterm (B : Finset α) (hB : B ∈ M.E.toFinset.powerset) :
      (∑ A ∈ B.powerset,
        (chainNullityVariables (monomial (matroidChainExponents M A B) 1)).coeff d) =
      if B ∈ matroidNullityOneFinsets M then
        ∑ A ∈ B.powerset.filter (· ∈ matroidNullityOneFinsets M),
          X false ^ (M.eRank.toNat - matroidFinsetRank M A) *
            X true ^ (M.eRank.toNat - matroidFinsetRank M B) else 0 := by
    have hexp (A : Finset α) (hA : A ∈ B.powerset) :
        (chainNullityVariables (monomial (matroidChainExponents M A B) 1)).coeff d =
          if A ∈ matroidNullityOneFinsets M ∧ B ∈ matroidNullityOneFinsets M then
            X false ^ (M.eRank.toNat - matroidFinsetRank M A) *
              X true ^ (M.eRank.toNat - matroidFinsetRank M B) else 0 := by
      have hBE := Finset.mem_powerset.mp hB
      have hAE := (Finset.mem_powerset.mp hA).trans hBE
      rw [matroidChainExponents, chainNullityVariables_monomial, coeff_C_mul]
      simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial, he,
        mem_matroidNullityOneFinsets, hBE, hAE, true_and, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl hexp]
    by_cases h : B ∈ matroidNullityOneFinsets M
    · simp [h, Finset.sum_filter]
    · simp [h]
  simp only [matroidSecondChainWhitneyNullitySlice, matroidSecondChainWhitney, map_sum, coeff_sum]
  change (∑ B ∈ M.E.toFinset.powerset, ∑ A ∈ B.powerset,
    (chainNullityVariables (monomial (matroidChainExponents M A B) 1)).coeff d) = _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext B
  simp [mem_matroidNullityOneFinsets]

private abbrev TwoLaurent := LaurentPolynomial (LaurentPolynomial ℤ)

private def uPower (i : ℤ) : TwoLaurent := LaurentPolynomial.T i

private def vPower (i : ℤ) : TwoLaurent := LaurentPolynomial.C (LaurentPolynomial.T i)

/-- The literal specialization `Ξ(u,v) = u^(r+1) [b₁ b₂] W²(v,(uv)⁻¹;b₁,b₂)`,
in Laurent polynomials in `u` over Laurent polynomials in `v`. -/
theorem matroidNullityOneProfile_eq_laurentSpecialization {α : Type*} [Fintype α]
    (M : Matroid α) :
    let C₀ : ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ) :=
      LaurentPolynomial.C.comp LaurentPolynomial.C
    let U : ℤ → LaurentPolynomial (LaurentPolynomial ℤ) := LaurentPolynomial.T
    let V : ℤ → LaurentPolynomial (LaurentPolynomial ℤ) :=
      fun i => LaurentPolynomial.C (LaurentPolynomial.T i)
    eval₂Hom C₀ (fun b => if b then V 1 else U 1)
      (map (Nat.castRingHom ℤ) (matroidNullityOneProfile M)) =
      U (M.eRank.toNat + 1) * eval₂Hom C₀ (fun b => if b then U (-1) * V (-1) else V 1)
        (matroidSecondChainWhitneyNullitySlice M) := by
  dsimp only
  rw [matroidNullityOneProfile_eq_sum_pairs, matroidSecondChainWhitneyNullitySlice_eq_sum_pairs]
  simp only [map_sum, map_mul, map_pow, map_X, eval₂Hom_X', Bool.false_eq_true, ite_true, ite_false]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro A hA
  have hnB := (mem_matroidNullityOneFinsets M B).mp hB
  have hnA := (mem_matroidNullityOneFinsets M A).mp (Finset.mem_filter.mp hA).2
  have hab := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  have hrA := matroidFinsetRank_le_rank M A
  have hrB := matroidFinsetRank_le_rank M B
  have hcA := matroidFinsetRank_le_card M A
  have hcB := matroidFinsetRank_le_card M B
  let a := M.eRank.toNat - matroidFinsetRank M A
  let b := M.eRank.toNat - matroidFinsetRank M B
  have hu : (M.eRank.toNat : ℤ) + 1 + (b : ℤ) * (-1) = B.card := by
    dsimp [b]
    omega
  have hv : (a : ℤ) * 1 + (b : ℤ) * (-1) = ((B.card - A.card : ℕ) : ℤ) := by
    dsimp [a, b]
    omega
  change uPower 1 ^ B.card * vPower 1 ^ (B.card - A.card) =
    uPower (M.eRank.toNat + 1) * (vPower 1 ^ a * (uPower (-1) * vPower (-1)) ^ b)
  symm
  simp only [uPower, vPower, mul_pow, LaurentPolynomial.T_pow, ← map_pow]
  calc
    _ = (LaurentPolynomial.T ((M.eRank.toNat : ℤ) + 1) * LaurentPolynomial.T ((b : ℤ) * (-1))) *
        (LaurentPolynomial.C (LaurentPolynomial.T ((a : ℤ) * 1)) *
          LaurentPolynomial.C (LaurentPolynomial.T ((b : ℤ) * (-1)))) := by ac_rfl
    _ = _ := by
      rw [← map_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, hu, hv]
      simp

end
end DaisyRips
