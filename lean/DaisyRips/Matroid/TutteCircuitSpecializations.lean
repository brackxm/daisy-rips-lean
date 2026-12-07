/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SphereDeletionContraction
import DaisyRips.Matroid.TuttePositivity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

open Finset Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def brylawskiTransform (r : ℕ) (p : MvPolynomial Bool ℤ) : Polynomial ℤ :=
  ∑ d ∈ p.support, C (p.coeff d) * (1 + X) ^ (d false + d true) * X ^ (r - d false)

private def brylawskiEval : MvPolynomial Bool ℤ →+* LaurentPolynomial ℤ :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C
    (fun b => if b then 1 + LaurentPolynomial.T 1 else 1 + LaurentPolynomial.T (-1))

private theorem brylawskiTransform_toLaurent (p : MvPolynomial Bool ℤ) (r : ℕ)
    (hr : p.degreeOf false ≤ r) :
    toLaurent (brylawskiTransform r p) = LaurentPolynomial.T r * brylawskiEval p := by
  have hx : (1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-1) * (1 + LaurentPolynomial.T 1) := by
    rw [mul_add, mul_one, ← LaurentPolynomial.T_add]
    norm_num [add_comm]
  unfold brylawskiTransform
  simp only [map_sum, map_mul, map_pow, map_add, map_one, toLaurent_C, toLaurent_X]
  rw [brylawskiEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdle := (MvPolynomial.le_degreeOf_of_mem_support false hd).trans hr
  rw [Fintype.prod_bool]
  simp only [ite_eq_left, Bool.false_eq_true, ite_false]
  rw [hx, mul_pow, pow_add, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  have hT : (LaurentPolynomial.T (R := ℤ) (r - d false : ℕ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T r * LaurentPolynomial.T (-(d false : ℤ)) := by
    rw [← LaurentPolynomial.T_add, Nat.cast_sub hdle]
    congr 1
  simp only [mul_one, mul_neg_one, hT]
  ring

private theorem brylawskiTransform_mul {p q : MvPolynomial Bool ℤ} {r s : ℕ}
    (hp : p.degreeOf false ≤ r) (hq : q.degreeOf false ≤ s) :
    brylawskiTransform (r + s) (p * q) = brylawskiTransform r p * brylawskiTransform s q := by
  apply toLaurent_injective
  rw [map_mul, brylawskiTransform_toLaurent p r hp, brylawskiTransform_toLaurent q s hq,
    brylawskiTransform_toLaurent (p * q) (r + s)
      ((MvPolynomial.degreeOf_mul_le false p q).trans (Nat.add_le_add hp hq)),
    map_mul, Nat.cast_add, LaurentPolynomial.T_add]
  ring

private theorem brylawskiTransform_eval_neg_one (r : ℕ) (p : MvPolynomial Bool ℤ) :
    (brylawskiTransform r p).eval (-1) = p.coeff 0 * (-1) ^ r := by
  unfold brylawskiTransform
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, add_neg_cancel]
  by_cases hz : (0 : Bool →₀ ℕ) ∈ p.support
  · rw [Finset.sum_eq_single_of_mem 0 hz]
    · simp
    · intro d _ hd
      have hpos : d false + d true ≠ 0 := by
        intro h
        apply hd
        ext b
        cases b <;> simp <;> omega
      simp [zero_pow hpos]
  · have hc : p.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hz
    rw [hc, zero_mul]
    apply Finset.sum_eq_zero
    intro d hd
    have hpos : d false + d true ≠ 0 := by
      intro h
      apply hz
      have he : d = 0 := by ext b; cases b <;> simp <;> omega
      exact he ▸ hd
    simp [zero_pow hpos]

private theorem brylawskiTransform_natDegree_le (r : ℕ) (p : MvPolynomial Bool ℤ)
    (hr : p.degreeOf false ≤ r) :
    (brylawskiTransform r p).natDegree ≤ r + p.degreeOf true := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  have hle := (MvPolynomial.le_degreeOf_of_mem_support false hd).trans hr
  have htrue := MvPolynomial.le_degreeOf_of_mem_support true hd
  have h1 : (1 + (X : Polynomial ℤ)).natDegree ≤ 1 := by
    simp
  have he := Polynomial.natDegree_pow_le_of_le (d false + d true) h1
  apply (Polynomial.natDegree_mul_le.trans ?_)
  rw [Polynomial.natDegree_X_pow]
  have hh : (C (p.coeff d) * (1 + X) ^ (d false + d true)).natDegree ≤ d false + d true := by
    simpa using Polynomial.natDegree_mul_le_of_le
      (p := C (p.coeff d)) (m := 0) (n := d false + d true) (by simp) (by simp)
  omega

private theorem degreeOf_tutteFactor_le (i b : Bool) (k : ℕ) :
    (((MvPolynomial.X b : MvPolynomial Bool ℤ) - 1) ^ k).degreeOf i ≤ if i = b then k else 0 := by
  refine (MvPolynomial.degreeOf_pow_le i _ k).trans ?_
  have h := MvPolynomial.degreeOf_sub_le i (MvPolynomial.X b : MvPolynomial Bool ℤ) 1
  by_cases he : i = b
  · subst b
    simpa using Nat.mul_le_mul_left k h
  · simp [he, MvPolynomial.degreeOf_X_of_ne he] at h ⊢
    simp [h]

private theorem matroidNullity_le_groundNullity {α : Type*} [Fintype α]
    (M : Matroid α) {S : Finset α} (hS : S ⊆ M.E.toFinset) :
    S.card - matroidFinsetRank M S ≤ M.E.toFinset.card - M.eRank.toNat := by
  have hS' : (S : Set α) ⊆ M.E := by simpa using hS
  have h := M.eRank_le_encard_add_eRk_compl (M.E \ (S : Set α))
  have he : M.E \ (M.E \ (S : Set α)) = (S : Set α) := by
    ext x
    exact ⟨fun hx => by
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩,
      fun hx => ⟨hS' hx, fun hn => hn.2 hx⟩⟩
  have hd : (M.E \ (S : Set α)).encard = ((M.E.toFinset \ S).card : ℕ∞) := by
    rw [← Set.coe_toFinset M.E, ← Finset.coe_sdiff, Set.encard_eq_coe_toFinset_card,
      Finset.toFinset_coe, Finset.toFinset_coe]
  rw [he, hd] at h
  have hf := (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne
  have h' := ENat.toNat_le_toNat h (by simp [hf])
  rw [ENat.toNat_add (by simp) hf, ENat.toNat_natCast, Finset.card_sdiff_of_subset hS] at h'
  have hr := matroidFinsetRank_le_card M S
  have hcard := Finset.card_le_card hS
  change M.eRank.toNat ≤ M.E.toFinset.card - S.card + matroidFinsetRank M S at h'
  omega

private theorem matroidTutte_degreeOf_false_le {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidTuttePolynomial M).degreeOf false ≤ M.eRank.toNat := by
  unfold matroidTuttePolynomial
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro S _
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hx := degreeOf_tutteFactor_le false false (M.eRank.toNat - matroidFinsetRank M S)
  have hy := degreeOf_tutteFactor_le false true (S.card - matroidFinsetRank M S)
  simp at hx hy
  omega

private theorem matroidTutte_degreeOf_true_le {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidTuttePolynomial M).degreeOf true ≤ M.E.toFinset.card - M.eRank.toNat := by
  unfold matroidTuttePolynomial
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro S hS
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hx := degreeOf_tutteFactor_le true false (M.eRank.toNat - matroidFinsetRank M S)
  have hy := degreeOf_tutteFactor_le true true (S.card - matroidFinsetRank M S)
  simp at hx hy
  have hn := matroidNullity_le_groundNullity M (Finset.mem_powerset.mp hS)
  omega

private theorem brylawskiTransform_matroid {α : Type*} [Fintype α] (M : Matroid α) :
    brylawskiTransform M.eRank.toNat (matroidTuttePolynomial M) =
      (1 + X) ^ M.E.toFinset.card := by
  apply toLaurent_injective
  rw [brylawskiTransform_toLaurent _ _ (matroidTutte_degreeOf_false_le M),
    matroidTuttePolynomial, map_sum, Finset.mul_sum]
  have hx : brylawskiEval (MvPolynomial.X false - 1) = LaurentPolynomial.T (-1) := by
    simp [brylawskiEval]
  have hy : brylawskiEval (MvPolynomial.X true - 1) = LaurentPolynomial.T 1 := by
    simp [brylawskiEval]
  simp only [map_mul, map_pow, hx, hy, LaurentPolynomial.T_pow, map_add, map_one, toLaurent_X]
  have hterm (S : Finset α) :
      LaurentPolynomial.T (R := ℤ) M.eRank.toNat *
        (LaurentPolynomial.T (((M.eRank.toNat - matroidFinsetRank M S : ℕ) : ℤ) * (-1)) *
          LaurentPolynomial.T (((S.card - matroidFinsetRank M S : ℕ) : ℤ) * 1)) =
      LaurentPolynomial.T 1 ^ S.card := by
    rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, LaurentPolynomial.T_pow]
    have hr := matroidFinsetRank_le_rank M S
    have hc := matroidFinsetRank_le_card M S
    rw [Nat.cast_sub hr, Nat.cast_sub hc]
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.sum_powerset_apply_card, add_comm (1 : LaurentPolynomial ℤ) (LaurentPolynomial.T 1), add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, nsmul_eq_mul]
  exact mul_comm _ _

private theorem brylawskiTransform_raise (p : MvPolynomial Bool ℤ) {r s : ℕ}
    (hs : p.degreeOf false ≤ s) (h : s ≤ r) :
    brylawskiTransform r p = X ^ (r - s) * brylawskiTransform s p := by
  apply toLaurent_injective
  rw [map_mul, brylawskiTransform_toLaurent p s hs, brylawskiTransform_toLaurent p r (hs.trans h),
    map_pow, toLaurent_X, LaurentPolynomial.T_pow, ← mul_assoc, ← LaurentPolynomial.T_add]
  simp only [Nat.cast_sub h, mul_one, sub_add_cancel]

theorem matroidTuttePolynomial_degreeOf_false {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidTuttePolynomial M).degreeOf false = M.eRank.toNat := by
  have hle := matroidTutte_degreeOf_false_le M
  refine hle.antisymm ?_
  by_contra hn
  have hp : M.eRank.toNat - (matroidTuttePolynomial M).degreeOf false ≠ 0 := by omega
  have h :=
    (brylawskiTransform_matroid M).symm.trans (brylawskiTransform_raise _ (le_refl _) hle)
  have he := congrArg (Polynomial.eval (0 : ℤ)) h
  simp [zero_pow hp] at he


private theorem degreeOf_both_eq_zero_eq_C {p : MvPolynomial Bool ℤ}
    (hx : p.degreeOf false = 0) (hy : p.degreeOf true = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext d
  by_cases hd : d = 0
  · rw [hd, MvPolynomial.coeff_zero_C]
  · rw [MvPolynomial.coeff_C_of_ne_zero hd]
    apply MvPolynomial.notMem_support_iff.mp
    intro hs
    apply hd
    ext b
    cases b
    · simpa [hx] using MvPolynomial.le_degreeOf_of_mem_support false hs
    · simpa [hy] using MvPolynomial.le_degreeOf_of_mem_support true hs

private theorem brylawskiTransform_nonunit_factor_constant_zero {p : MvPolynomial Bool ℤ}
    {n : ℕ} (hnu : ¬ IsUnit p)
    (hdiv : brylawskiTransform (p.degreeOf false) p ∣ (1 + X) ^ n)
    (hdeg : (brylawskiTransform (p.degreeOf false) p).natDegree =
      p.degreeOf false + p.degreeOf true) :
    p.coeff 0 = 0 := by
  have hp : Prime (1 + (X : Polynomial ℤ)) := by
    simpa [add_comm, sub_neg_eq_add] using Polynomial.prime_X_sub_C (-1 : ℤ)
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp n).mp hdiv
  by_cases hz : i = 0
  · have hu : IsUnit (brylawskiTransform (p.degreeOf false) p) := by
      simpa [hz, associated_one_iff_isUnit] using hi
    have hdeg0 : (brylawskiTransform (p.degreeOf false) p).natDegree = 0 := by
      have he := degree_eq_degree_of_associated hi
      simpa [hz] using Polynomial.natDegree_eq_of_degree_eq he
    have hx : p.degreeOf false = 0 := by omega
    have hy : p.degreeOf true = 0 := by omega
    have hu' := hu.map (Polynomial.evalRingHom (-1 : ℤ))
    change IsUnit ((brylawskiTransform (p.degreeOf false) p).eval (-1)) at hu'
    rw [brylawskiTransform_eval_neg_one, hx, pow_zero, mul_one] at hu'
    exact (hnu ((degreeOf_both_eq_zero_eq_C hx hy).symm ▸ hu'.map MvPolynomial.C)).elim
  · have hd : (1 + X : Polynomial ℤ) ∣ brylawskiTransform (p.degreeOf false) p :=
      (dvd_pow_self _ hz).trans hi.symm.dvd
    have hz' := map_dvd (Polynomial.evalRingHom (-1 : ℤ)) hd
    change (1 + X : Polynomial ℤ).eval (-1) ∣ (brylawskiTransform (p.degreeOf false) p).eval (-1) at hz'
    rw [brylawskiTransform_eval_neg_one] at hz'
    have hprod : p.coeff 0 * (-1) ^ p.degreeOf false = 0 := by simpa using hz'
    exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero _ (by decide))

/-- The nonzero linear-coefficient form of the Tutte irreducibility theorem,
using the Brylawski substitution of Goodall, Jouve, and Sereni. -/
theorem matroidTutte_irreducible_of_linearCoeff_ne_zero {α : Type*} [Fintype α]
    (M : Matroid α) (b : Bool)
    (hb : (matroidTuttePolynomial M).coeff (Finsupp.single b 1) ≠ 0) :
    Irreducible (matroidTuttePolynomial M) := by
  have hs : Finsupp.single b 1 ≠ (0 : Bool →₀ ℕ) := by simp
  refine ⟨fun h => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    exact hb (hc ▸ MvPolynomial.coeff_C_of_ne_zero hs c)
  · by_contra hn
    push Not at hn
    have hp : p ≠ 0 := by intro h; exact hb (by simp [hpq, h])
    have hq : q ≠ 0 := by intro h; exact hb (by simp [hpq, h])
    have hx := MvPolynomial.degreeOf_mul_eq (n := false) hp hq
    have hy := MvPolynomial.degreeOf_mul_eq (n := true) hp hq
    rw [← hpq, matroidTuttePolynomial_degreeOf_false] at hx
    rw [← hpq] at hy
    have hyb := matroidTutte_degreeOf_true_le M
    have hm := brylawskiTransform_mul (p := p) (q := q) (le_refl _) (le_refl _)
    rw [← hpq, ← hx, brylawskiTransform_matroid] at hm
    have hprime : Prime (1 + (X : Polynomial ℤ)) := by
      simpa [add_comm, sub_neg_eq_add] using Polynomial.prime_X_sub_C (-1 : ℤ)
    have hfne := pow_ne_zero M.E.toFinset.card hprime.ne_zero
    have hpne : brylawskiTransform (p.degreeOf false) p ≠ 0 :=
      fun h => hfne (hm.trans (by simp [h]))
    have hqne : brylawskiTransform (q.degreeOf false) q ≠ 0 :=
      fun h => hfne (hm.trans (by simp [h]))
    have hsum := congrArg natDegree hm
    rw [natDegree_mul hpne hqne] at hsum
    have hn' : ((1 + (X : Polynomial ℤ)) ^ M.E.toFinset.card).natDegree = M.E.toFinset.card := by
      simp
    rw [hn'] at hsum
    have hpb := brylawskiTransform_natDegree_le (p.degreeOf false) p (le_refl _)
    have hqb := brylawskiTransform_natDegree_le (q.degreeOf false) q (le_refl _)
    have hle : M.eRank.toNat ≤ M.E.toFinset.card := by
      simpa only [matroidFinsetRank, Set.coe_toFinset, Matroid.eRk_ground] using
        matroidFinsetRank_le_card M M.E.toFinset
    have hpd : (brylawskiTransform (p.degreeOf false) p).natDegree =
        p.degreeOf false + p.degreeOf true := by omega
    have hqd : (brylawskiTransform (q.degreeOf false) q).natDegree =
        q.degreeOf false + q.degreeOf true := by omega
    have hp0 := brylawskiTransform_nonunit_factor_constant_zero hn.1
      ⟨_, hm⟩ hpd
    have hq0 := brylawskiTransform_nonunit_factor_constant_zero hn.2
      ⟨_, hm.trans (mul_comm _ _)⟩ hqd
    apply hb
    have hd := congrArg (fun f => (MvPolynomial.pderiv b f).coeff 0) hpq
    rw [MvPolynomial.coeff_pderiv] at hd
    simp only [zero_add, Finsupp.zero_apply, Nat.cast_zero, mul_one] at hd
    rw [hd, ← MvPolynomial.constantCoeff_eq, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      MvPolynomial.constantCoeff_eq p, MvPolynomial.constantCoeff_eq q, hp0, hq0]
    simp

/-- The independence enumerator is the ordinary Tutte polynomial at
`(1 + z⁻¹, 1)`, multiplied by `z^rank`. The identity in Laurent
polynomials includes rank zero and matroids with proper ambient ground. -/
theorem matroidIndependenceEnumerator_eq_tutte_reciprocal {α : Type*} [Fintype α]
    (M : Matroid α) :
    Polynomial.toLaurent (faceEnumerator (matroidIndependenceFamily M)) =
      LaurentPolynomial.T (M.eRank.toNat : ℤ) *
        MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (Int.castRingHom ℚ))
          (fun b => cond b 1 (1 + LaurentPolynomial.T (-1))) (matroidTuttePolynomial M) := by
  let r := M.eRank.toNat
  let F := (matroidIndependenceFamily M).toFinset
  have hsets : (M.E.toFinset.powerset.filter fun S : Finset α => M.Indep (S : Set α)) = F := by
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Set.mem_toFinset, mem_matroidIndependenceFamily]
    exact ⟨And.right, fun h => ⟨by simpa using h.subset_ground, h⟩⟩
  have hterm (S : Finset α) :
      LaurentPolynomial.T (r : ℤ) *
        ((LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) ^ (r - matroidFinsetRank M S) *
          0 ^ (S.card - matroidFinsetRank M S)) =
      if M.Indep (S : Set α) then LaurentPolynomial.T (S.card : ℤ) else 0 := by
    by_cases h : M.Indep (S : Set α)
    · have hrank := (matroidFinsetRank_eq_card_iff M S).mpr h
      have hle : S.card ≤ r := hrank ▸ matroidFinsetRank_le_rank M S
      simp only [h, ite_eq_left, hrank, Nat.sub_self, pow_zero, mul_one, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add]
      congr 1
      rw [Nat.cast_sub hle]
      ring
    · have hn := mt (matroidFinsetNullity_eq_zero_iff M S).mp h
      simp [h, zero_pow hn]
  have hx : (1 + LaurentPolynomial.T (-1) - 1 : LaurentPolynomial ℚ) =
      LaurentPolynomial.T (-1) := by abel
  simp only [faceEnumerator, matroidTuttePolynomial, map_sum, map_pow, Polynomial.toLaurent_X,
    MvPolynomial.eval₂Hom_X', map_mul, map_sub, map_one, Bool.cond_false, Bool.cond_true,
    hx, sub_self, Finset.mul_sum]
  change (∑ S ∈ F, LaurentPolynomial.T 1 ^ S.card) =
    ∑ S ∈ M.E.toFinset.powerset,
      LaurentPolynomial.T (r : ℤ) *
        (LaurentPolynomial.T (-1) ^ (r - matroidFinsetRank M S) *
          0 ^ (S.card - matroidFinsetRank M S))
  simp_rw [hterm]
  rw [← Finset.sum_filter, hsets]
  simp only [LaurentPolynomial.T_pow, Int.mul_one]

/-- The independence enumerator is determined by the ordinary Tutte polynomial. -/
theorem matroidIndependenceEnumerator_eq_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (h : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    faceEnumerator (matroidIndependenceFamily M) = faceEnumerator (matroidIndependenceFamily N) := by
  have hr : M.eRank.toNat = N.eRank.toNat := by
    rw [← matroidTuttePolynomial_degreeOf_false, ← matroidTuttePolynomial_degreeOf_false, h]
  apply Polynomial.toLaurent_injective
  rw [matroidIndependenceEnumerator_eq_tutte_reciprocal,
    matroidIndependenceEnumerator_eq_tutte_reciprocal, hr, h]

/-- A rank-connected matroid has no nontrivial rank-additive partition. -/
def MatroidRankConnected {α : Type*} [Fintype α] (M : Matroid α) : Prop :=
  ∀ X Y : Finset α, Disjoint X Y → X ∪ Y = M.E.toFinset → X.Nonempty → Y.Nonempty →
    M.eRank.toNat < matroidFinsetRank M X + matroidFinsetRank M Y

private theorem matroidFinsetRank_submod {α : Type*} (M : Matroid α) (S T : Finset α) :
    matroidFinsetRank M (S ∩ T) + matroidFinsetRank M (S ∪ T) ≤
      matroidFinsetRank M S + matroidFinsetRank M T := by
  have hf (X : Finset α) : M.eRk (X : Set α) ≠ ⊤ :=
    (M.isRkFinite_of_finite X.finite_toSet).eRk_lt_top.ne
  have h := M.eRk_submod (S : Set α) (T : Set α)
  rw [← Finset.coe_inter, ← Finset.coe_union] at h
  have hl := ENat.toNat_le_toNat h (by simp [hf])
  simpa only [ENat.toNat_add (hf _) (hf _), matroidFinsetRank] using hl

private theorem matroidFinsetRank_mono' {α : Type*} (M : Matroid α)
    {A B : Finset α} (h : A ⊆ B) : matroidFinsetRank M A ≤ matroidFinsetRank M B :=
  ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr h))
    (M.isRkFinite_of_finite B.finite_toSet).eRk_lt_top.ne

theorem matroidFinsetRank_partition {α : Type*} (M : Matroid α)
    {S T W : Finset α} (hd : Disjoint S T) (hW : W ⊆ S ∪ T)
    (hST : matroidFinsetRank M (S ∪ T) = matroidFinsetRank M S + matroidFinsetRank M T) :
    matroidFinsetRank M W = matroidFinsetRank M (W ∩ S) + matroidFinsetRank M (W ∩ T) := by
  have h1 := matroidFinsetRank_submod M W S
  have h2 := matroidFinsetRank_submod M (W ∪ S) T
  have he : (W ∪ S) ∩ T = W ∩ T := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty]
  have hu : W ∪ S ∪ T = S ∪ T := by
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hW]
  rw [he, hu, hST] at h2
  have hp := matroidFinsetRank_submod M (W ∩ S) (W ∩ T)
  have he' : (W ∩ S) ∪ (W ∩ T) = W := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW]
  rw [he'] at hp
  omega

private theorem matroidFinsetRank_insert_bounds {α : Type*} (M : Matroid α) (e : α) (S : Finset α) :
    matroidFinsetRank M S ≤ matroidFinsetRank M (insert e S) ∧
      matroidFinsetRank M (insert e S) ≤ matroidFinsetRank M S + 1 := by
  refine ⟨matroidFinsetRank_mono' M (Finset.subset_insert _ _), ?_⟩
  have h := matroidFinsetRank_submod M ({e} : Finset α) S
  have h' := matroidFinsetRank_le_card M ({e} : Finset α)
  rw [Finset.singleton_union] at h
  simp at h'
  omega

theorem MatroidRankConnected.delete_or_contract {α : Type*} [Fintype α] {M : Matroid α}
    (hM : MatroidRankConnected M) {e : α} (he : M.IsNonloop e) (hce : ¬ M.IsColoop e) :
    MatroidRankConnected (M ＼ {e}) ∨ MatroidRankConnected (M ／ {e}) := by
  classical
  by_contra hn
  simp only [not_or] at hn
  let G := M.E.toFinset.erase e
  have hGD : (M ＼ {e}).E.toFinset = G := by
    rw [matroidDeleteElem_groundFinset, Finset.sdiff_singleton_eq_erase]
  have hGC : (M ／ {e}).E.toFinset = G := by
    rw [matroidContractElem_groundFinset, Finset.sdiff_singleton_eq_erase]
  have hG : insert e G = M.E.toFinset :=
    Finset.insert_erase (Set.mem_toFinset.mpr he.mem_ground)
  have hd := hn.1
  have hc := hn.2
  unfold MatroidRankConnected at hd hc
  push Not at hd hc
  obtain ⟨S, T, hST, hSTG, hsne, htne, hSTle⟩ := hd
  obtain ⟨U, V, hUV, hUVG, hune, hvne, hUVle⟩ := hc
  rw [hGD] at hSTG
  rw [hGC] at hUVG
  have hSs : S ⊆ G := hSTG ▸ Finset.subset_union_left
  have hTs : T ⊆ G := hSTG ▸ Finset.subset_union_right
  have hUs : U ⊆ G := hUVG ▸ Finset.subset_union_left
  have hVs : V ⊆ G := hUVG ▸ Finset.subset_union_right
  have hRankDel := matroidRank_deleteElem_of_not_isColoop M e hce
  have hrG : matroidFinsetRank M G = M.eRank.toNat := by
    rw [matroidRank_deleteElem, Finset.sdiff_singleton_eq_erase] at hRankDel
    exact hRankDel
  have hDel (A : Finset α) (hA : A ⊆ G) :
      matroidFinsetRank (M ＼ {e}) A = matroidFinsetRank M A := by
    apply matroidFinsetRank_deleteElem
    rwa [Finset.sdiff_singleton_eq_erase]
  have hCon (A : Finset α) (hA : A ⊆ G) :
      matroidFinsetRank (M ／ {e}) A + 1 = matroidFinsetRank M (insert e A) := by
    have hh := matroidFinsetRank_contractElem_add_singleton M e he.mem_ground A
      (by rwa [Finset.sdiff_singleton_eq_erase])
    rwa [matroidFinsetRank_singleton_of_isNonloop M e he] at hh
  have hrC : (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat := by
    simpa only [matroidFinsetRank_singleton_of_isNonloop M e he] using
      matroidRank_contractElem_add_singleton M e he.mem_ground
  have hsmallST := matroidFinsetRank_submod M S T
  rw [hSTG, hrG] at hsmallST
  rw [hDel S hSs, hDel T hTs, hRankDel] at hSTle
  have hSTeq : matroidFinsetRank M (S ∪ T) = matroidFinsetRank M S + matroidFinsetRank M T := by
    rw [hSTG, hrG]
    omega
  have hsplit {A B : Finset α} (hAB : Disjoint A B) (hABG : A ∪ B = G)
      (hne : B.Nonempty) :
      M.eRank.toNat < matroidFinsetRank M (insert e A) + matroidFinsetRank M B := by
    apply hM _ B _ _ (Finset.insert_nonempty _ _) hne
    · rw [Finset.disjoint_insert_left]
      refine ⟨fun hb => ?_, hAB⟩
      have hbG : e ∈ G := hABG ▸ Finset.mem_union_right A hb
      exact Finset.notMem_erase e M.E.toFinset hbG
    · rw [Finset.insert_union, hABG, hG]
  have hSi : matroidFinsetRank M (insert e S) = matroidFinsetRank M S + 1 := by
    have h := hsplit hST hSTG htne
    have hb := matroidFinsetRank_insert_bounds M e S
    rw [hSTG, hrG] at hSTeq
    omega
  have hTi : matroidFinsetRank M (insert e T) = matroidFinsetRank M T + 1 := by
    have h := hsplit hST.symm (by simpa only [Finset.union_comm] using hSTG) hsne
    have hb := matroidFinsetRank_insert_bounds M e T
    rw [hSTG, hrG] at hSTeq
    omega
  have hUc := hCon U hUs
  have hVc := hCon V hVs
  have hUi : matroidFinsetRank M (insert e U) = matroidFinsetRank M U := by
    have h := hsplit hUV.symm (by simpa only [Finset.union_comm] using hUVG) hune
    have hb := matroidFinsetRank_insert_bounds M e U
    omega
  have hVi : matroidFinsetRank M (insert e V) = matroidFinsetRank M V := by
    have h := hsplit hUV hUVG hvne
    have hb := matroidFinsetRank_insert_bounds M e V
    omega
  have hU := matroidFinsetRank_partition M hST (hSTG.symm ▸ hUs) hSTeq
  have hV := matroidFinsetRank_partition M hST (hSTG.symm ▸ hVs) hSTeq
  have hSU : (U ∩ S) ∪ (V ∩ S) = S := by
    rw [← Finset.union_inter_distrib_right, hUVG, Finset.inter_eq_right.mpr hSs]
  have hTU : (U ∩ T) ∪ (V ∩ T) = T := by
    rw [← Finset.union_inter_distrib_right, hUVG, Finset.inter_eq_right.mpr hTs]
  have hsl := matroidFinsetRank_submod M (U ∩ S) (V ∩ S)
  have htl := matroidFinsetRank_submod M (U ∩ T) (V ∩ T)
  rw [hSU] at hsl
  rw [hTU] at htl
  have hspl :
      matroidFinsetRank M (U ∩ S) + matroidFinsetRank M (V ∩ S) = matroidFinsetRank M S ∨
      matroidFinsetRank M (U ∩ T) + matroidFinsetRank M (V ∩ T) = matroidFinsetRank M T := by
    rw [hSTG, hrG] at hSTeq
    omega
  have hg (A B : Finset α) (hAB : Disjoint A B) (hABG : A ∪ B = G)
      (hBAi : matroidFinsetRank M (insert e B) = matroidFinsetRank M B + 1)
      (hp : matroidFinsetRank M (U ∩ A) + matroidFinsetRank M (V ∩ A) = matroidFinsetRank M A)
      (hrest : matroidFinsetRank M A + matroidFinsetRank M B = M.eRank.toNat) : False := by
    let W := (V ∩ A) ∪ B
    have hAG : A ⊆ G := hABG ▸ Finset.subset_union_left
    have hpart : (U ∩ A) ∪ W = G := by
      dsimp [W]
      rw [← Finset.union_assoc, ← Finset.union_inter_distrib_right, hUVG,
        Finset.inter_eq_right.mpr hAG, hABG]
    have hWd : Disjoint W (U ∩ A) := by
      dsimp [W]
      rw [Finset.disjoint_union_left]
      exact ⟨hUV.symm.mono Finset.inter_subset_left Finset.inter_subset_left,
        hAB.symm.mono Finset.Subset.rfl Finset.inter_subset_right⟩
    have hVw : V ⊆ W := by
      intro v hv
      have hvG := hVs hv
      rw [← hABG, Finset.mem_union] at hvG
      exact hvG.elim (fun h => Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h⟩))
        (Finset.mem_union_right _)
    have hWi : matroidFinsetRank M (insert e W) = matroidFinsetRank M W := by
      have h := matroidFinsetRank_submod M (insert e V) W
      have heW : e ∉ W := by
        intro heW
        have hbG : e ∈ G := hpart ▸ Finset.mem_union_right _ heW
        exact Finset.notMem_erase e M.E.toFinset hbG
      have hi : insert e V ∩ W = V := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_inter]
        constructor
        · rintro ⟨rfl | hx, hw⟩
          · exact (heW hw).elim
          · exact hx
        · exact fun hx => ⟨Or.inr hx, hVw hx⟩
      rw [hi, Finset.insert_union, Finset.union_eq_right.mpr hVw, hVi] at h
      have h' := matroidFinsetRank_insert_bounds M e W
      omega
    have hUne : (U ∩ A).Nonempty := by
      by_contra hno
      have huB : U ⊆ B := by
        intro u hu
        have hg := hUs hu
        rw [← hABG, Finset.mem_union] at hg
        rcases hg with huA | huB
        · exact (hno ⟨u, Finset.mem_inter.mpr ⟨hu, huA⟩⟩).elim
        · exact huB
      have h := matroidFinsetRank_submod M (insert e U) B
      have heB : e ∉ B := by
        intro hb
        have hbG : e ∈ G := hABG ▸ Finset.mem_union_right _ hb
        exact Finset.notMem_erase e M.E.toFinset hbG
      have hi : insert e U ∩ B = U := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_inter]
        constructor
        · rintro ⟨rfl | hx, hw⟩
          · exact (heB hw).elim
          · exact hx
        · exact fun hx => ⟨Or.inr hx, huB hx⟩
      rw [hi, Finset.insert_union, Finset.union_eq_right.mpr huB, hUi, hBAi] at h
      omega
    have hcontra := hsplit hWd (by simpa only [Finset.union_comm] using hpart) hUne
    rw [hWi] at hcontra
    have hw := matroidFinsetRank_submod M (V ∩ A) B
    change matroidFinsetRank M ((V ∩ A) ∩ B) + matroidFinsetRank M W ≤ _ at hw
    omega
  rw [hSTG, hrG] at hSTeq
  exact hspl.elim (fun h => hg S T hST hSTG hTi h hSTeq.symm)
    (fun h => hg T S hST.symm (by simpa only [Finset.union_comm] using hSTG) hSi h
      (by simpa only [add_comm] using hSTeq.symm))

/-- A nonempty rank-connected matroid has a nonzero linear coefficient in
its ordinary Tutte polynomial, including the singleton loop case. -/
theorem MatroidRankConnected.exists_linearCoeff_ne_zero {α : Type*} [Fintype α]
    {M : Matroid α} (hM : MatroidRankConnected M) (hne : M.E.Nonempty) :
    ∃ b : Bool, (matroidTuttePolynomial M).coeff (Finsupp.single b 1) ≠ 0 := by
  have H (n : ℕ) (N : Matroid α) (hN : MatroidRankConnected N) (hne : N.E.Nonempty)
      (hn : N.E.toFinset.card = n) :
      ∃ b : Bool, (matroidTuttePolynomial N).coeff (Finsupp.single b 1) ≠ 0 := by
    induction n using Nat.strong_induction_on generalizing N with
    | ind n ih =>
      obtain ⟨e, he⟩ := hne
      have hef := Set.mem_toFinset.mpr he
      let S := N.E.toFinset.erase e
      have hs := Finset.card_erase_of_mem hef
      change S.card = N.E.toFinset.card - 1 at hs
      have hdel : (N ＼ {e}).E.toFinset = S := by
        rw [matroidDeleteElem_groundFinset, Finset.sdiff_singleton_eq_erase]
      have hcon : (N ／ {e}).E.toFinset = S := by
        rw [matroidContractElem_groundFinset, Finset.sdiff_singleton_eq_erase]
      have hcard := Finset.card_pos.mpr (show N.E.toFinset.Nonempty from ⟨e, hef⟩)
      by_cases h1 : n = 1
      · have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hNdel : N ＼ {e} = Matroid.emptyOn α := by
          apply Matroid.ground_eq_empty_iff.mp
          rw [← Set.coe_toFinset (N ＼ {e}).E, hdel, hempty, Finset.coe_empty]
        have hNcon : N ／ {e} = Matroid.emptyOn α := by
          apply Matroid.ground_eq_empty_iff.mp
          rw [← Set.coe_toFinset (N ／ {e}).E, hcon, hempty, Finset.coe_empty]
        by_cases hl : N.IsLoop e
        · refine ⟨true, ?_⟩
          simp [matroidTuttePolynomial_loop N e hl, hNdel, MvPolynomial.coeff_X]
        · have hsne := (Matroid.not_isLoop_iff he).mp hl
          have hr := matroidRank_contractElem_add_singleton N e he
          rw [hNcon, matroidFinsetRank_singleton_of_isNonloop N e hsne] at hr
          have hr' : N.eRank.toNat = 1 := by simpa using hr.symm
          refine ⟨false, ?_⟩
          rw [matroidTuttePolynomial_delete_contraction_split N e he, hNdel, hNcon, hr',
            matroidFinsetRank_singleton_of_isNonloop N e hsne, matroidTuttePolynomial_emptyOn]
          simp [MvPolynomial.coeff_X]
      · have hsne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hsplit : N.eRank.toNat < matroidFinsetRank N {e} + matroidFinsetRank N S := by
          apply hN {e} S
          · simp [S]
          · rw [Finset.singleton_union, show insert e S = N.E.toFinset from Finset.insert_erase hef]
          · simp
          · exact hsne
        have hnloop : ¬ N.IsLoop e := by
          intro hl
          rw [matroidFinsetRank_singleton_of_isLoop N e hl, zero_add] at hsplit
          exact (not_lt_of_ge (matroidFinsetRank_le_rank N S)) hsplit
        have hncoloop : ¬ N.IsColoop e := by
          intro hc
          have hh := matroidRank_contractElem_add_singleton N e he
          rw [N.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hc),
            matroidRank_deleteElem, Finset.sdiff_singleton_eq_erase] at hh
          change matroidFinsetRank N S + matroidFinsetRank N {e} = N.eRank.toNat at hh
          omega
        have ht := matroidTuttePolynomial_delete_contraction N e he hnloop hncoloop
        have hminor := hN.delete_or_contract ((Matroid.not_isLoop_iff he).mp hnloop) hncoloop
        rcases hminor with hd | hc
        · have hdne : (N ＼ {e}).E.Nonempty := by
            obtain ⟨x, hx⟩ := hsne
            have hx' : x ∈ (N ＼ {e}).E.toFinset := by rwa [hdel]
            exact ⟨x, Set.mem_toFinset.mp hx'⟩
          obtain ⟨b, hb⟩ := ih _ (by rw [hdel]; omega) _ hd hdne rfl
          refine ⟨b, ?_⟩
          rw [ht, AddMonoidAlgebra.coeff_add]
          change (matroidTuttePolynomial (N ＼ {e})).coeff (Finsupp.single b 1) +
            (matroidTuttePolynomial (N ／ {e})).coeff (Finsupp.single b 1) ≠ 0
          have hnD := matroidTuttePolynomial_coeff_nonneg (N ＼ {e}) (Finsupp.single b 1)
          have hnC := matroidTuttePolynomial_coeff_nonneg (N ／ {e}) (Finsupp.single b 1)
          omega
        · have hcne : (N ／ {e}).E.Nonempty := by
            obtain ⟨x, hx⟩ := hsne
            have hx' : x ∈ (N ／ {e}).E.toFinset := by rwa [hcon]
            exact ⟨x, Set.mem_toFinset.mp hx'⟩
          obtain ⟨b, hb⟩ := ih _ (by rw [hcon]; omega) _ hc hcne rfl
          refine ⟨b, ?_⟩
          rw [ht, AddMonoidAlgebra.coeff_add]
          change (matroidTuttePolynomial (N ＼ {e})).coeff (Finsupp.single b 1) +
            (matroidTuttePolynomial (N ／ {e})).coeff (Finsupp.single b 1) ≠ 0
          have hnD := matroidTuttePolynomial_coeff_nonneg (N ＼ {e}) (Finsupp.single b 1)
          have hnC := matroidTuttePolynomial_coeff_nonneg (N ／ {e}) (Finsupp.single b 1)
          omega
  exact H _ M hM hne rfl

namespace MatroidDirectSum

/-- Ordinary Tutte sufficiency for finite direct sums follows from sufficiency
for their irreducible component polynomials. -/
theorem profile_circuit_sphereCount_eq_of_tutte_eq (D E : MatroidDirectSum.{u})
    [LinearOrder D.groundType] [LinearOrder E.groundType]
    (hD : ∀ M ∈ D.components, Irreducible (componentTutte M))
    (hE : ∀ N ∈ E.components, Irreducible (componentTutte N))
    (hdet : ∀ M ∈ D.components, ∀ N ∈ E.components, componentTutte M = componentTutte N →
      matroidNullityOneProfile M.matroid = matroidNullityOneProfile N.matroid)
    (hT : matroidTuttePolynomial D.matroid = matroidTuttePolynomial E.matroid) :
    matroidNullityOneProfile D.matroid = matroidNullityOneProfile E.matroid ∧
      matroidCircuitPolynomial D.matroid = matroidCircuitPolynomial E.matroid ∧
      explicitGlobalSphereCount (matroidIndependenceFamily D.matroid) =
        explicitGlobalSphereCount (matroidIndependenceFamily E.matroid) := by
  obtain ⟨hI, hΞ, hR⟩ := invariants_eq_of_tutte_eq D E hD hE
    (fun M hM N hN h => ⟨matroidIndependenceEnumerator_eq_of_tutte_eq h, hdet M hM N hN h⟩) hT
  exact ⟨hΞ, hR, sphereCount_eq_of_invariants_eq hI hR⟩

/-- The same reconstruction applies when each component is certified by a
nonzero linear coefficient of its Tutte polynomial. -/
theorem profile_circuit_sphereCount_eq_of_tutte_eq_of_linearCoeff (D E : MatroidDirectSum.{u})
    [LinearOrder D.groundType] [LinearOrder E.groundType]
    (hD : ∀ M ∈ D.components, ∃ b : Bool, (componentTutte M).coeff (Finsupp.single b 1) ≠ 0)
    (hE : ∀ N ∈ E.components, ∃ b : Bool, (componentTutte N).coeff (Finsupp.single b 1) ≠ 0)
    (hdet : ∀ M ∈ D.components, ∀ N ∈ E.components, componentTutte M = componentTutte N →
      matroidNullityOneProfile M.matroid = matroidNullityOneProfile N.matroid)
    (hT : matroidTuttePolynomial D.matroid = matroidTuttePolynomial E.matroid) :
    matroidNullityOneProfile D.matroid = matroidNullityOneProfile E.matroid ∧
      matroidCircuitPolynomial D.matroid = matroidCircuitPolynomial E.matroid ∧
      explicitGlobalSphereCount (matroidIndependenceFamily D.matroid) =
        explicitGlobalSphereCount (matroidIndependenceFamily E.matroid) := by
  apply profile_circuit_sphereCount_eq_of_tutte_eq D E _ _ hdet hT
  · intro M hM
    obtain ⟨b, hb⟩ := hD M hM
    exact matroidTutte_irreducible_of_linearCoeff_ne_zero M.matroid b hb
  · intro N hN
    obtain ⟨b, hb⟩ := hE N hN
    exact matroidTutte_irreducible_of_linearCoeff_ne_zero N.matroid b hb

/-- For nonempty connected components, ordinary Tutte sufficiency for the
nullity-one profile passes to the direct sum and gives all three invariants. -/
theorem profile_circuit_sphereCount_eq_of_tutte_eq_of_connected (D E : MatroidDirectSum.{u})
    [LinearOrder D.groundType] [LinearOrder E.groundType]
    (hD : ∀ M ∈ D.components, MatroidRankConnected M.matroid ∧ M.matroid.E.Nonempty)
    (hE : ∀ N ∈ E.components, MatroidRankConnected N.matroid ∧ N.matroid.E.Nonempty)
    (hdet : ∀ M ∈ D.components, ∀ N ∈ E.components, componentTutte M = componentTutte N →
      matroidNullityOneProfile M.matroid = matroidNullityOneProfile N.matroid)
    (hT : matroidTuttePolynomial D.matroid = matroidTuttePolynomial E.matroid) :
    matroidNullityOneProfile D.matroid = matroidNullityOneProfile E.matroid ∧
      matroidCircuitPolynomial D.matroid = matroidCircuitPolynomial E.matroid ∧
      explicitGlobalSphereCount (matroidIndependenceFamily D.matroid) =
        explicitGlobalSphereCount (matroidIndependenceFamily E.matroid) := by
  apply profile_circuit_sphereCount_eq_of_tutte_eq_of_linearCoeff D E _ _ hdet hT
  · intro M hM
    exact (hD M hM).1.exists_linearCoeff_ne_zero (hD M hM).2
  · intro N hN
    exact (hE N hN).1.exists_linearCoeff_ne_zero (hE N hN).2

end MatroidDirectSum

/-- The closures of the circuits that occur in the circuit polynomial. -/
def matroidCircuitClosureFlats {α : Type*} [Fintype α] (M : Matroid α) : Finset (Set α) :=
  (matroidCircuitFinsets M).image fun C : Finset α => M.closure (C : Set α)

/-- The number of circuits spanning a specified flat. -/
def matroidCircuitClosureCount {α : Type*} [Fintype α] (M : Matroid α) (F : Set α) : ℕ :=
  ((matroidCircuitFinsets M).filter fun C : Finset α => M.closure (C : Set α) = F).card

theorem matroidCircuitClosureFlats_isFlat {α : Type*} [Fintype α] (M : Matroid α)
    {F : Set α} (hF : F ∈ matroidCircuitClosureFlats M) : M.IsFlat F := by
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hF
  exact M.isFlat_closure _

private theorem matroidCircuitClosure_rank {α : Type*} [Fintype α] {M : Matroid α}
    {C : Finset α} (hC : M.IsCircuit (C : Set α)) :
    (M.eRk (M.closure (C : Set α))).toNat = C.card - 1 := by
  rw [M.eRk_closure_eq]
  have h := congrArg ENat.toNat hC.eRk_add_one_eq
  rw [ENat.toNat_add (M.isRkFinite_of_finite C.finite_toSet).eRk_lt_top.ne (by simp)] at h
  simp only [ENat.toNat_one, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at h
  omega

/-- Group the circuit polynomial by the actual flat spanned by each circuit. -/
theorem matroidCircuitPolynomial_eq_sum_closureFlats {α : Type*} [Fintype α] (M : Matroid α) :
    matroidCircuitPolynomial M =
      ∑ F ∈ matroidCircuitClosureFlats M,
        matroidCircuitClosureCount M F •
          (matroidIndependentSetCount (M ／ F) • X ^ (M.eRk F).toNat) := by
  unfold matroidCircuitPolynomial
  have hm : ∀ C ∈ matroidCircuitFinsets M, M.closure (C : Set α) ∈ matroidCircuitClosureFlats M :=
    fun C hC => Finset.mem_image.mpr ⟨C, hC, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro F _
  rw [matroidCircuitClosureCount, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨hc, hF⟩ := Finset.mem_filter.mp hC
  have hr := matroidCircuitClosure_rank ((mem_matroidCircuitFinsets M C).mp hc)
  rw [hF] at hr
  rw [matroidCircuitContractionCount, hF, hr]

private theorem map_independentSetCount_smul_X_pow {α : Type*} [Fintype α]
    (M : Matroid α) (k : ℕ) :
    (matroidIndependentSetCount M • (X : Polynomial ℕ) ^ k).map (Nat.castRingHom ℤ) =
      C (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2) (matroidTuttePolynomial M)) * X ^ k := by
  rw [matroidTuttePolynomial_eval_two_one]
  simp only [nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.C_eq_natCast]

/-- The circuit-contraction polynomial uses the ordinary Tutte evaluation
of the contraction by each circuit closure. -/
theorem matroidCircuitPolynomial_eq_sum_circuits_tutte {α : Type*} [Fintype α]
    (M : Matroid α) :
    (matroidCircuitPolynomial M).map (Nat.castRingHom ℤ) =
      ∑ S ∈ matroidCircuitFinsets M,
        C (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
          (matroidTuttePolynomial (M ／ M.closure (S : Set α)))) * X ^ (S.card - 1) := by
  rw [matroidCircuitPolynomial, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun S _ =>
    map_independentSetCount_smul_X_pow (M ／ M.closure (S : Set α)) (S.card - 1)

/-- The overlap polynomial sums Tutte values over the circuits whose
closures avoid the distinguished element. -/
theorem matroidPointedOverlapPolynomial_eq_sum_circuits_tutte {α : Type*} [Fintype α]
    (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    (matroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℤ) =
      ∑ S ∈ (matroidCircuitFinsets M).filter (fun S : Finset α => e ∉ M.closure (S : Set α)),
        C (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
          (matroidTuttePolynomial (M ／ (M.closure (S : Set α) ∪ {e})))) * X ^ (S.card - 1) := by
  rw [matroidPointedOverlapPolynomial_eq_sum_circuits M he, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun S _ =>
    map_independentSetCount_smul_X_pow (M ／ (M.closure (S : Set α) ∪ {e})) (S.card - 1)

/-- Subtracting the overlap from the contracted circuit polynomial gives
the Tutte-weighted sum over circuits containing the distinguished element. -/
theorem matroidCircuitPolynomial_contractElem_sub_overlap_eq_sum_circuits_tutte
    {α : Type*} [Fintype α] (M : Matroid α) {e : α} (he : M.IsNonloop e) :
    (matroidCircuitPolynomial (M ／ {e})).map (Nat.castRingHom ℤ) -
        (matroidPointedOverlapPolynomial M e).map (Nat.castRingHom ℤ) =
      ∑ S ∈ (matroidCircuitFinsets M).filter (e ∈ ·),
        C (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
          (matroidTuttePolynomial (M ／ M.closure (S : Set α)))) * X ^ (S.card - 2) := by
  rw [matroidCircuitPolynomial_contractElem_eq_overlap_add_pointed M he, Polynomial.map_add,
    add_sub_cancel_left, matroidPointedCircuitPolynomial, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun S _ =>
    map_independentSetCount_smul_X_pow (M ／ M.closure (S : Set α)) (S.card - 2)

/-- The grouped coefficients are the ordinary Tutte counts of the
contractions by the circuit closures. -/
theorem matroidCircuitPolynomial_eq_sum_closureFlats_tutte {α : Type*} [Fintype α]
    (M : Matroid α) :
    (matroidCircuitPolynomial M).map (Nat.castRingHom ℤ) =
      ∑ F ∈ matroidCircuitClosureFlats M,
        matroidCircuitClosureCount M F •
          (C (MvPolynomial.eval (fun b => cond b (1 : ℤ) 2)
            (matroidTuttePolynomial (M ／ F))) * X ^ (M.eRk F).toNat) := by
  rw [matroidCircuitPolynomial_eq_sum_closureFlats, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro F _
  change Polynomial.mapRingHom (Nat.castRingHom ℤ) (_ • _) = _
  rw [map_nsmul]
  exact congrArg (matroidCircuitClosureCount M F • ·)
    (map_independentSetCount_smul_X_pow (M ／ F) (M.eRk F).toNat)

/-- The circuit contribution to the sphere count is one sixth of the
third derivative of the circuit polynomial at one. -/
theorem matroidSphereCount_eq_faces_add_circuitDerivative {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (faceSizeSphereCount (matroidIndependenceFamily M) : ℚ) +
        ((matroidCircuitPolynomial M).map (Nat.castRingHom ℚ)).derivative.derivative.derivative.eval 1 / 6 := by
  rw [← matroidCircuitCorrection_eq_third_derivative_eval_one,
    ← Nat.cast_add, matroidExplicitGlobalSphereCount_circuitFormula]
  rfl

end

end DaisyRips
