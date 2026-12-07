/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.BinaryWordEnumerators
import DaisyRips.Combinatorics.RationalSphereFamilies
import Mathlib.Data.List.Infix

open Polynomial Finset
open scoped Classical

namespace DaisyRips

private def no111From (budget : ℕ) : List Bool → Prop
  | [] => True
  | false :: w => no111From 2 w
  | true :: w => match budget with
    | 0 => False
    | k + 1 => no111From k w

/-- The state with budget two recognizes exactly the words avoiding the substring 111. -/
private theorem no111From_iff (w : List Bool) :
    no111From 2 w ↔ ¬ [true, true, true] <:+: w := by
  have h (k : ℕ) (hk : k ≤ 2) (t : List Bool) :
      no111From k t ↔ ¬ [true, true, true] <:+: t ∧
        ¬ List.replicate (k + 1) true <+: t := by
    induction t generalizing k with
    | nil => simp [no111From, List.IsInfix]
    | cons a t ih =>
      cases a with
      | false =>
        have he := ih 2 (by decide)
        have he' : no111From 2 t ↔ ¬ [true, true, true] <:+: t :=
          ⟨fun ht => (he.mp ht).1, fun ht => he.mpr ⟨ht, fun hp => ht hp.isInfix⟩⟩
        simpa [no111From, List.infix_cons_iff, List.replicate_succ] using he'
      | true =>
        cases k with
        | zero => simp [no111From]
        | succ k =>
          have he := ih k (by omega)
          simp only [no111From, he, List.infix_cons_iff, List.replicate_succ,
            List.cons_prefix_cons, not_or, true_and]
          have hprefix : [true, true] <+: t → List.replicate (k + 1) true <+: t := by
            intro ht
            have hk' : k = 0 ∨ k = 1 := by omega
            rcases hk' with rfl | rfl
            · exact (show [true] <+: [true, true] from ⟨[true], rfl⟩).trans ht
            · exact ht
          tauto
  have he := h 2 (by decide) w
  exact ⟨fun hw => (he.mp hw).1, fun hw => he.mpr ⟨hw, fun hp => hw hp.isInfix⟩⟩

private def no111LanguageFrom (budget : ℕ) : Language Bool :=
  {w | no111From budget w}

/-- The binary language defined by the forbidden substring 111. -/
def no111Language : Language Bool :=
  no111LanguageFrom 2

theorem no111Language_mem_iff (w : List Bool) :
    w ∈ no111Language ↔ ¬ [true, true, true] <:+: w :=
  no111From_iff w

theorem no111Language_isRegular : no111Language.IsRegular := by
  let M : DFA Bool (Option (Fin 3)) :=
    ⟨fun q a => q.bind fun b => if a then
        if b = 2 then some 1 else if b = 1 then some 0 else none
      else some 2, some 2, {q | q.isSome = true}⟩
  have he (w : List Bool) (q : Option (Fin 3)) :
      (M.evalFrom q w).isSome = true ↔ ∃ k, q = some k ∧ no111From k.val w := by
    induction w generalizing q with
    | nil => cases q <;> simp [no111From]
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      cases q with
      | none => simp [M]
      | some k =>
        fin_cases k <;> cases a <;> simp [M, no111From]
  refine ⟨_, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change (M.evalFrom (some 2) w).isSome = true ↔ no111From 2 w
  simpa using he w (some 2)

/-- The downset of binary words on `n` coordinates with no occurrence of `111`. -/
def no111Family (n : ℕ) : Set (Finset (Fin n)) :=
  regularDownsetSlice no111Language n

private theorem no111Family_not_mem_iff (n : ℕ) (S : Finset (Fin n)) :
    S ∉ no111Family n ↔ ∃ (a b c : Fin n), b.val = a.val + 1 ∧ c.val = b.val + 1 ∧
      a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  change ¬no111From 2 (List.ofFn (supportWordBit S)) ↔ _
  rw [no111From_iff, not_not, List.infix_iff_getElem?]
  have getBit (j : Fin n) : (List.ofFn (supportWordBit S))[j.val]? = some true ↔ j ∈ S := by
    have hj : j.val < (List.ofFn (supportWordBit S)).length := by simp
    rw [List.getElem?_eq_getElem hj]
    simp [supportWordBit]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.length_ofFn] at hi
    simp only [List.length_cons, List.length_nil] at hi
    have hi' : i + 2 < n := by omega
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, by omega⟩
    let c : Fin n := ⟨i + 2, hi'⟩
    refine ⟨a, b, c, rfl, by simp [b, c, Nat.add_assoc], ?_, ?_, ?_⟩
    · exact (getBit a).mp (by simpa [a] using h 0 (by decide))
    · exact (getBit b).mp (by simpa [b, Nat.add_comm] using h 1 (by decide))
    · exact (getBit c).mp (by simpa [c, Nat.add_comm] using h 2 (by decide))
  · rintro ⟨a, b, c, hab, hbc, ha, hb, hc⟩
    refine ⟨a.val, ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil, List.length_ofFn]
      have h := c.isLt
      omega
    · intro i hi
      have hia : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hia with rfl | rfl | rfl
      · simpa using (getBit a).mpr ha
      · have he : b.val = 1 + a.val := by omega
        simpa [he] using (getBit b).mpr hb
      · have he : c.val = 2 + a.val := by omega
        simpa [he] using (getBit c).mpr hc

theorem no111Family_downClosed (n : ℕ) : DownClosed (no111Family n) := by
  intro S T hS hTS
  by_contra ht
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := (no111Family_not_mem_iff n T).mp ht
  exact (no111Family_not_mem_iff n S).mpr ⟨a, b, c, hab, hbc, hTS ha, hTS hb, hTS hc⟩ hS

theorem no111Family_nonempty (n : ℕ) : (no111Family n).Nonempty := by
  refine ⟨∅, ?_⟩
  by_contra h
  obtain ⟨a, _, _, _, _, ha, _, _⟩ := (no111Family_not_mem_iff n ∅).mp h
  exact Finset.notMem_empty _ ha

theorem no111Family_minimalNonfaces (n : ℕ) (S : Finset (Fin n)) :
    IsMinimalNonface (no111Family n) S ↔ ∃ a b c : Fin n,
      b.val = a.val + 1 ∧ c.val = b.val + 1 ∧ S = {a, b, c} := by
  have hcard {a b c : Fin n} (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
      ({a, b, c} : Finset (Fin n)).card = 3 := by
    have ab : a ≠ b := by intro h; rw [h] at hab; omega
    have bc : b ≠ c := by intro h; rw [h] at hbc; omega
    have ac : a ≠ c := by intro h; rw [h] at hab; omega
    simp [ab, bc, ac]
  constructor
  · rintro ⟨hn, hm⟩
    obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩ := (no111Family_not_mem_iff n S).mp hn
    have hs : ({a,b,c} : Finset (Fin n)) ⊆ S := by simp [Finset.insert_subset_iff, ha,hb,hc]
    by_cases he : S = {a,b,c}
    · exact ⟨a,b,c,hab,hbc,he⟩
    · exact False.elim ((no111Family_not_mem_iff n {a,b,c}).mpr
        ⟨a,b,c,hab,hbc,by simp,by simp,by simp⟩
        (hm _ (ssubset_of_subset_of_ne hs (Ne.symm he))))
  · rintro ⟨a,b,c,hab,hbc,rfl⟩
    refine ⟨(no111Family_not_mem_iff n _).mpr ⟨a,b,c,hab,hbc,by simp,by simp,by simp⟩, ?_⟩
    intro T ht
    by_contra hn
    obtain ⟨x,y,z,hxy,hyz,hx,hy,hz⟩ := (no111Family_not_mem_iff n T).mp hn
    have hs : ({x,y,z} : Finset (Fin n)) ⊆ T := by simp [Finset.insert_subset_iff, hx,hy,hz]
    have hlo := Finset.card_le_card hs
    have hhi := Finset.card_lt_card ht
    rw [hcard hxy hyz] at hlo
    rw [hcard hab hbc] at hhi
    omega

theorem no111Family_has_three_element_minimalNonface {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset (Fin n), IsMinimalNonface (no111Family n) S ∧ S.card = 3 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  refine ⟨{a, b, c}, (no111Family_minimalNonfaces n _).mpr ⟨a, b, c, rfl, rfl, rfl⟩, ?_⟩
  have ab : a ≠ b := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have bc : b ≠ c := fun he => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val he)
  have ac : a ≠ c := fun he => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val he)
  simp [ab, bc, ac]

/-- The no-`111` family is nonflag once three consecutive coordinates
are available. A flag family is the independence family of its nonedge graph. -/
theorem no111Family_ne_graphIndependenceFamily {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) : no111Family n ≠ graphIndependenceFamily G := by
  intro h
  obtain ⟨S, hS, hcard⟩ := no111Family_has_three_element_minimalNonface hn
  rw [h] at hS
  have hle := graphIndependenceFamily_minimal_nonfaces G S hS
  omega

private noncomputable def no111EnumeratorFrom (budget n : ℕ) : Polynomial ℚ :=
  binaryWordEnumerator (no111LanguageFrom budget) n

private theorem no111EnumeratorFrom_zero (budget : ℕ) : no111EnumeratorFrom budget 0 = 1 := by
  rw [no111EnumeratorFrom, binaryWordEnumerator_zero]
  have h : [] ∈ no111LanguageFrom budget := trivial
  rw [ite_eq_left h]

private theorem no111EnumeratorFrom_succ_zero (n : ℕ) :
    no111EnumeratorFrom 0 (n + 1) = no111EnumeratorFrom 2 n := by
  rw [no111EnumeratorFrom, binaryWordEnumerator_succ]
  change no111EnumeratorFrom 2 n + X * binaryWordEnumerator (0 : Language Bool) n = _
  rw [binaryWordEnumerator, markedWordEnumerator_empty, mul_zero, add_zero]

private theorem no111EnumeratorFrom_succ_succ (k n : ℕ) :
    no111EnumeratorFrom (k + 1) (n + 1) =
      no111EnumeratorFrom 2 n + X * no111EnumeratorFrom k n := by
  rw [no111EnumeratorFrom, binaryWordEnumerator_succ]
  rfl

private theorem no111Enumerator_eq (n : ℕ) :
    faceEnumerator (no111Family n) = no111EnumeratorFrom 2 n :=
  (binaryWordEnumerator_eq_faceEnumerator _ _).symm

theorem no111Enumerator_initial :
    faceEnumerator (no111Family 0) = 1 ∧
      faceEnumerator (no111Family 1) = 1 + X ∧
      faceEnumerator (no111Family 2) = (1 + X)^2 := by
  simp only [no111Enumerator_eq]
  refine ⟨no111EnumeratorFrom_zero _, ?_, ?_⟩
  · rw [show 1 = 0 + 1 by rfl, no111EnumeratorFrom_succ_succ 1 0]
    simp [no111EnumeratorFrom_zero]
  · rw [show 2 = 1 + 1 by rfl, no111EnumeratorFrom_succ_succ 1 1,
      no111EnumeratorFrom_succ_succ 1 0, no111EnumeratorFrom_succ_succ 0 0]
    simp [no111EnumeratorFrom_zero]
    ring

theorem no111Enumerator_recurrence (n : ℕ) :
    faceEnumerator (no111Family (n + 3)) = faceEnumerator (no111Family (n + 2)) +
      X * faceEnumerator (no111Family (n + 1)) + X^2 * faceEnumerator (no111Family n) := by
  simp only [no111Enumerator_eq]
  rw [no111EnumeratorFrom_succ_succ 1 (n + 2), no111EnumeratorFrom_succ_succ 0 (n + 1),
    no111EnumeratorFrom_succ_zero]
  ring

/-- The enumerator numerator, with the size variable outside the marking variable. -/
noncomputable def no111EnumeratorNumerator : Polynomial (Polynomial ℚ) :=
  monomial 0 1 + monomial 1 X + monomial 2 (X ^ 2)

/-- The enumerator denominator, with the size variable outside the marking variable. -/
noncomputable def no111EnumeratorDenominator : Polynomial (Polynomial ℚ) :=
  monomial 0 1 - monomial 1 1 - monomial 2 X - monomial 3 (X ^ 2)

theorem no111EnumeratorSeries_mul_denominator :
    (no111EnumeratorDenominator : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (fun n => faceEnumerator (no111Family n)) =
      (no111EnumeratorNumerator : PowerSeries (Polynomial ℚ)) := by
  let T (n : ℕ) := faceEnumerator (no111Family n)
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n ((no111EnumeratorDenominator : PowerSeries (Polynomial ℚ)) *
    PowerSeries.mk T) = _
  simp only [no111EnumeratorDenominator, no111EnumeratorNumerator, Polynomial.coe_sub,
    sub_mul, map_sub, coeff_polynomialMonomial_mul_mk, Polynomial.coeff_coe, coeff_add,
    coeff_monomial_apply,
    Nat.zero_le, ite_true, Nat.sub_zero, one_mul]
  obtain ⟨h0, h1, h2⟩ := no111Enumerator_initial
  change T 0 = 1 at h0
  change T 1 = 1 + X at h1
  change T 2 = (1 + X) ^ 2 at h2
  rcases n with _ | _ | _ | n
  · norm_num [h0]
  · norm_num [h0, h1]
  · norm_num [h0, h1, h2]
    ring
  · have hrec : T (n + 3) = T (n + 2) + X * T (n + 1) + X^2 * T n :=
      no111Enumerator_recurrence n
    simp only [show 0 ≠ n + 3 by omega, show 1 ≠ n + 3 by omega,
      show 2 ≠ n + 3 by omega, show 1 ≤ n + 3 by omega,
      show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega,
      show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega, ite_true, ite_false, add_zero, hrec]
    ring

theorem no111EnumeratorSeries_eq_quotient :
    PowerSeries.mk (fun n => faceEnumerator (no111Family n)) =
      (no111EnumeratorNumerator : PowerSeries (Polynomial ℚ)) *
        PowerSeries.invOfUnit (no111EnumeratorDenominator : PowerSeries (Polynomial ℚ)) 1 := by
  apply powerSeries_eq_mul_invOfUnit_of_poly no111EnumeratorSeries_mul_denominator
  simp [no111EnumeratorDenominator, coeff_monomial]

private theorem taylor_one_X_sq :
    taylor 1 ((X : Polynomial ℚ) ^ 2) = X ^ 2 + C 2 * X + 1 := by
  rw [taylor_X_pow, C_1, map_ofNat C 2]
  ring

private theorem no111EnumeratorDenominator_taylor_zero :
    polynomialTaylorCoeff no111EnumeratorDenominator 0 = 1 - X - X ^ 2 - X ^ 3 := by
  simp only [no111EnumeratorDenominator, polynomialTaylorCoeff_sub,
    polynomialTaylorCoeff_monomial, taylor_coeff_zero, eval_one, eval_X, eval_pow, one_pow]
  simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- The numerator of the no-111 sphere-count generating function. -/
noncomputable def no111SphereNumerator : Polynomial ℚ :=
  X ^ 4 * (2 + 2 * X - 2 * X ^ 2 + 13 * X ^ 3 - 4 * X ^ 5 + 4 * X ^ 6 + X ^ 7)

/-- The denominator of the no-111 sphere-count generating function. -/
noncomputable def no111SphereDenominator : Polynomial ℚ :=
  (1 - X) * (1 - X - X ^ 2 - X ^ 3) ^ 4

private theorem no111SphereNumerator_eq :
    sphereSeriesNumerator no111EnumeratorNumerator no111EnumeratorDenominator =
      no111SphereNumerator := by
  simp only [sphereSeriesNumerator, no111SphereNumerator, no111EnumeratorNumerator,
    no111EnumeratorDenominator, polynomialTaylorCoeff_add, polynomialTaylorCoeff_sub,
    polynomialTaylorCoeff_monomial, taylor_X, taylor_one_X_sq, taylor_one, C_1,
    coeff_add, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow]
  norm_num [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_ofNat C 2]
  ring

private theorem no111SphereCount_eq_polynomial (n : ℕ) :
    (explicitGlobalSphereCount (no111Family n) : ℚ) =
      faceSpherePolynomialValue (faceEnumerator (no111Family n)) := by
  apply explicitGlobalSphereCount_eq_polynomial_of_minimal_nonfaces_degree_three
    (no111Family_downClosed n) (no111Family_nonempty n)
  intro S h
  obtain ⟨a,b,c,_,_,rfl⟩ := (no111Family_minimalNonfaces n S).mp h
  calc
    _ ≤ ({b,c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
    _ ≤ 3 := by
      have hh := Finset.card_insert_le b ({c} : Finset (Fin n))
      simp only [Finset.card_singleton] at hh
      omega

theorem no111SphereSeries_mul_denominator :
    (no111SphereDenominator : PowerSeries ℚ) *
      PowerSeries.mk (fun n => (explicitGlobalSphereCount (no111Family n) : ℚ)) =
      (no111SphereNumerator : PowerSeries ℚ) := by
  simpa only [no111EnumeratorDenominator_taylor_zero, no111SphereDenominator,
    no111SphereNumerator_eq, no111SphereCount_eq_polynomial] using
      spherePolynomialValueSeries_mul_exact_denominator no111EnumeratorSeries_mul_denominator

theorem no111SphereSeries_eq_quotient :
    PowerSeries.mk (fun n => (explicitGlobalSphereCount (no111Family n) : ℚ)) =
      (no111SphereNumerator : PowerSeries ℚ) * (no111SphereDenominator : PowerSeries ℚ)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr (by
    rw [mul_comm]
    exact no111SphereSeries_mul_denominator)
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simp [no111SphereDenominator]

theorem no111SphereCount_denominatorRecurrence :
    (⟨13, fun i => -(no111SphereDenominator.coeff (13 - i))⟩ : LinearRecurrence ℚ).IsSolution
      (fun n => (explicitGlobalSphereCount (no111Family n) : ℚ)) := by
  refine isSolution_of_generatingSeries_mul_polynomial_of_degrees
    (by simp [no111SphereDenominator]) no111SphereSeries_mul_denominator ?_ ?_
  · unfold no111SphereNumerator
    compute_degree!
  · unfold no111SphereDenominator
    compute_degree!

theorem no111SphereCount_isSolution :
    ∃ E : LinearRecurrence ℚ,
      E.IsSolution (fun n => (explicitGlobalSphereCount (no111Family n) : ℚ)) :=
  ⟨_, no111SphereCount_denominatorRecurrence⟩

private noncomputable def initialNo111SpherePolynomial : Polynomial ℚ :=
  C 2 * X ^ 4 + C 12 * X ^ 5 + C 46 * X ^ 6 + C 167 * X ^ 7 + C 529 * X ^ 8 +
    C 1541 * X ^ 9 + C 4251 * X ^ 10 + C 11181 * X ^ 11

private theorem initialNo111SpherePolynomial_certificate :
    no111SphereDenominator * initialNo111SpherePolynomial - no111SphereNumerator =
      X ^ 12 * (-28341 + 71982 * X + 11298 * X ^ 2 - 31571 * X ^ 3 -
        169955 * X ^ 4 - 2608 * X ^ 5 + 113984 * X ^ 6 + 182167 * X ^ 7 +
        36403 * X ^ 8 - 53020 * X ^ 9 - 81380 * X ^ 10 - 37794 * X ^ 11 -
        11181 * X ^ 12) := by
  simp only [no111SphereDenominator, no111SphereNumerator, initialNo111SpherePolynomial,
    map_ofNat]
  ring

/-- The first twelve sphere counts for the no-111 downsets. -/
theorem no111SphereCount_firstValues (i : Fin 12) :
    explicitGlobalSphereCount (no111Family i.val) =
      (![0, 0, 0, 0, 2, 12, 46, 167, 529, 1541, 4251, 11181] : Fin 12 → ℕ) i := by
  let B := PowerSeries.mk (fun n => (explicitGlobalSphereCount (no111Family n) : ℚ))
  let D := (no111SphereDenominator : PowerSeries ℚ)
  let A := (initialNo111SpherePolynomial : PowerSeries ℚ)
  obtain ⟨R, hR⟩ : (X : Polynomial ℚ) ^ 12 ∣
      no111SphereDenominator * initialNo111SpherePolynomial - no111SphereNumerator :=
    ⟨_, initialNo111SpherePolynomial_certificate⟩
  have hD : D⁻¹ * D = 1 := by
    refine PowerSeries.inv_mul_cancel _ ?_
    change PowerSeries.constantCoeff (no111SphereDenominator : PowerSeries ℚ) ≠ 0
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    simp [no111SphereDenominator]
  have hcert := congrArg (fun p : Polynomial ℚ => (p : PowerSeries ℚ)) hR
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hcert
  have hB : D * B = (no111SphereNumerator : PowerSeries ℚ) := no111SphereSeries_mul_denominator
  have hdiff : D * (B - A) = PowerSeries.X ^ 12 * (-(R : PowerSeries ℚ)) := by
    rw [mul_sub, hB]
    linear_combination -hcert
  have he : B - A = PowerSeries.X ^ 12 * (D⁻¹ * (-(R : PowerSeries ℚ))) := by
    calc
      _ = D⁻¹ * (D * (B - A)) := by rw [← mul_assoc, hD, one_mul]
      _ = _ := by rw [hdiff]; ring
  have hz := congrArg (PowerSeries.coeff i.val) he
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt i.isLt)] at hz
  have hcount : (explicitGlobalSphereCount (no111Family i.val) : ℚ) =
      initialNo111SpherePolynomial.coeff i.val := by
    simpa only [B, A, PowerSeries.coeff_mk, Polynomial.coeff_coe] using sub_eq_zero.mp hz
  have hvalue : initialNo111SpherePolynomial.coeff i.val =
      (((![0, 0, 0, 0, 2, 12, 46, 167, 529, 1541, 4251, 11181] : Fin 12 → ℕ) i) : ℚ) := by
    fin_cases i <;>
      norm_num [initialNo111SpherePolynomial, coeff_add, coeff_C_mul, coeff_X_pow]
  exact_mod_cast hcount.trans hvalue

open _root_.ContinuousMap in
theorem no111SphereModel (n : ℕ) :
    Nonempty (geometricRealization (scaleTwoRipsComplex (no111Family n)) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (no111Family n))) :=
  scaleTwoRips_countedSphereModel (no111Family_downClosed n) (no111Family_nonempty n)

end DaisyRips
