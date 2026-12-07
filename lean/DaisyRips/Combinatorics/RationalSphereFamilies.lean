/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.FiniteStateSphereCounts

open Polynomial Finset

namespace DaisyRips

/-- A polynomial monomial shifts the coefficients of a sequence and multiplies them by its coefficient. -/
theorem coeff_polynomialMonomial_mul_mk {R : Type*} [Semiring R]
    (T : ℕ → R) (d n : ℕ) (a : R) :
    PowerSeries.coeff n (((monomial d a : Polynomial R) : PowerSeries R) *
      PowerSeries.mk T) = if d ≤ n then a * T (n - d) else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', mul_ite, mul_zero,
    PowerSeries.coeff_mk]

theorem powerSeries_eq_mul_invOfUnit_of_poly {R : Type*} [CommRing R]
    {F : PowerSeries R} {P Q : Polynomial R} (h : (Q : PowerSeries R) * F = P)
    (hQ : Q.coeff 0 = 1) :
    F = (P : PowerSeries R) * PowerSeries.invOfUnit (Q : PowerSeries R) 1 := by
  have hc : PowerSeries.constantCoeff (Q : PowerSeries R) = ↑(1 : Rˣ) := by
    simpa only [Polynomial.constantCoeff_coe, Units.val_one] using hQ
  rw [← h, mul_comm (Q : PowerSeries R) F, mul_assoc, PowerSeries.mul_invOfUnit _ _ hc, mul_one]

/-- Apply the specified normalized derivative at one to each coefficient
of a series in the size variable. -/
noncomputable def seriesTaylorCoeff (F : PowerSeries (Polynomial ℚ)) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (taylor 1 (PowerSeries.coeff n F)).coeff k

private noncomputable def polynomialTaylorCoeffLinear (k : ℕ) :
    Polynomial (Polynomial ℚ) →ₗ[ℚ] Polynomial ℚ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap ((Polynomial.lcoeff ℚ k).comp (taylor 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

noncomputable def polynomialTaylorCoeff (P : Polynomial (Polynomial ℚ)) (k : ℕ) :
    Polynomial ℚ :=
  polynomialTaylorCoeffLinear k P

private theorem polynomialTaylorCoeff_coeff (P : Polynomial (Polynomial ℚ)) (k n : ℕ) :
    (polynomialTaylorCoeff P k).coeff n = (taylor 1 (P.coeff n)).coeff k :=
  rfl

private theorem seriesTaylorCoeff_coe (P : Polynomial (Polynomial ℚ)) (k : ℕ) :
    seriesTaylorCoeff (P : PowerSeries (Polynomial ℚ)) k =
      (polynomialTaylorCoeff P k : PowerSeries ℚ) := by
  apply PowerSeries.ext
  intro n
  simp only [seriesTaylorCoeff, PowerSeries.coeff_mk, Polynomial.coeff_coe,
    polynomialTaylorCoeff_coeff]

/-- Taylor coefficients multiply by convolution, with each entry a series in the size variable. -/
theorem seriesTaylorCoeff_mul (F H : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    seriesTaylorCoeff (F * H) k =
      ∑ p ∈ antidiagonal k, seriesTaylorCoeff F p.1 * seriesTaylorCoeff H p.2 := by
  apply PowerSeries.ext
  intro n
  simp only [seriesTaylorCoeff, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
    taylor_mul, finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul]
  rw [Finset.sum_comm]

/-- The denominator specialized at the marking value one. -/
noncomputable def specializeSeriesDenominator (Q : Polynomial (Polynomial ℚ)) : Polynomial ℚ :=
  Q.map (Polynomial.evalRingHom 1)

private theorem polynomialTaylorCoeff_zero (Q : Polynomial (Polynomial ℚ)) :
    polynomialTaylorCoeff Q 0 = specializeSeriesDenominator Q := by
  ext n
  have he := congrArg (PowerSeries.coeff n) (seriesTaylorCoeff_coe Q 0)
  rw [Polynomial.coeff_coe] at he
  rw [← he]
  simp [seriesTaylorCoeff, specializeSeriesDenominator, Polynomial.coeff_map]

private theorem seriesTaylorCoeff_mul_shifted (Q : Polynomial (Polynomial ℚ))
    (F : PowerSeries (Polynomial ℚ)) (r k : ℕ)
    (hz : ∀ j < r, polynomialTaylorCoeff Q j = 0) :
    seriesTaylorCoeff ((Q : PowerSeries (Polynomial ℚ)) * F) (r + k) =
      ∑ i ∈ range (k + 1), (polynomialTaylorCoeff Q (r + i) : PowerSeries ℚ) *
        seriesTaylorCoeff F (k - i) := by
  rw [seriesTaylorCoeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [seriesTaylorCoeff_coe Q]
  rw [show (r + k).succ = r + (k + 1) by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ range r, (polynomialTaylorCoeff Q i : PowerSeries ℚ) *
      seriesTaylorCoeff F (r + k - i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hz i (mem_range.mp hi), Polynomial.coe_zero, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show r + k - (r + i) = k - i by omega]

private theorem seriesTaylorCoeff_mul_first_denominator_pow {F : PowerSeries (Polynomial ℚ)}
    {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) * F = P) (r k : ℕ)
    (hz : ∀ j < r, polynomialTaylorCoeff Q j = 0) :
    ∃ N : Polynomial ℚ, (polynomialTaylorCoeff Q r : PowerSeries ℚ) ^ (k + 1) *
      seriesTaylorCoeff F k = N := by
  let d := polynomialTaylorCoeff Q r
  let q := polynomialTaylorCoeff Q
  let p := polynomialTaylorCoeff P
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk := congrArg (seriesTaylorCoeff · (r + k)) h
    rw [seriesTaylorCoeff_mul_shifted Q F r k hz, Finset.sum_range_succ',
      seriesTaylorCoeff_coe P (r + k)] at hk
    simp only [Nat.sub_zero, Nat.add_zero] at hk
    have hc : (d : PowerSeries ℚ) * seriesTaylorCoeff F k =
        (p (r + k) : PowerSeries ℚ) -
          ∑ i ∈ range k, (q (r + (i + 1)) : PowerSeries ℚ) *
            seriesTaylorCoeff F (k - (i + 1)) :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hk)
    classical
    have hex (i : ℕ) (hi : i < k) := ih (k - (i + 1)) (by omega)
    let N (i : ℕ) := if hi : i < k then (hex i hi).choose else 0
    refine ⟨d ^ k * p (r + k) - ∑ i ∈ range k, d ^ i * q (r + (i + 1)) * N i, ?_⟩
    rw [pow_succ, mul_assoc, hc, mul_sub, Finset.mul_sum]
    have hcoe : ((∑ i ∈ range k, d ^ i * q (r + (i + 1)) * N i : Polynomial ℚ) :
        PowerSeries ℚ) = ∑ i ∈ range k,
          ((d ^ i * q (r + (i + 1)) * N i : Polynomial ℚ) : PowerSeries ℚ) :=
      map_sum Polynomial.coeToPowerSeries.ringHom _ _
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, hcoe]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have ih' := (hex i hi').choose_spec
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      show N i = (hex i hi').choose from dite_eq_left hi', ← ih']
    have hpow : (d : PowerSeries ℚ) ^ k =
        (d : PowerSeries ℚ) ^ i * (d : PowerSeries ℚ) ^ (k - (i + 1) + 1) := by
      rw [← pow_add, show i + (k - (i + 1) + 1) = k by omega]
    change (d : PowerSeries ℚ) ^ k * _ = _
    rw [hpow]
    ring

/-- The kth Taylor coefficient of a polynomial quotient has a polynomial
numerator over the (k+1)st power of the specialized denominator. -/
theorem seriesTaylorCoeff_mul_denominator_pow {F : PowerSeries (Polynomial ℚ)}
    {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) * F = P) (k : ℕ) :
    ∃ N : Polynomial ℚ, (specializeSeriesDenominator Q : PowerSeries ℚ) ^ (k + 1) *
      seriesTaylorCoeff F k = N := by
  simpa only [polynomialTaylorCoeff_zero] using
    seriesTaylorCoeff_mul_first_denominator_pow h 0 k (fun j hj => by omega)

/-- Apply the sphere-count functional coefficient by coefficient.
The Taylor coefficients normalize the second and third derivatives by 2! and 3!. -/
theorem spherePolynomialValueSeries_eq_taylor (P : ℕ → Polynomial ℚ) :
    let F := PowerSeries.mk P
    PowerSeries.mk (fun n => faceSpherePolynomialValue (P n)) =
      (1 - PowerSeries.X)⁻¹ - seriesTaylorCoeff F 0 + seriesTaylorCoeff F 1 -
        seriesTaylorCoeff F 2 + 2 * seriesTaylorCoeff F 3 := by
  dsimp only
  rw [← constantOneSeries_eq_inv, two_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_mk, seriesTaylorCoeff,
    faceSpherePolynomialValue_eq_taylor, two_mul]

private theorem spherePolynomialValueSeries_mul_first_denominator {I : ℕ → Polynomial ℚ}
    {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) * PowerSeries.mk I = P) (r : ℕ)
    (hz : ∀ j < r, polynomialTaylorCoeff Q j = 0) :
    ∃ N : Polynomial ℚ, (((1 - X) * (polynomialTaylorCoeff Q r) ^ 4 : Polynomial ℚ) :
      PowerSeries ℚ) * PowerSeries.mk (fun n => faceSpherePolynomialValue (I n)) = N := by
  let d := polynomialTaylorCoeff Q r
  let F := PowerSeries.mk I
  have hN (k : ℕ) (hk : k ≤ 3) : ∃ N : Polynomial ℚ,
      (d : PowerSeries ℚ) ^ 4 * seriesTaylorCoeff F k = N := by
    obtain ⟨N, hN⟩ := seriesTaylorCoeff_mul_first_denominator_pow h r k hz
    refine ⟨d ^ (3 - k) * N, ?_⟩
    rw [Polynomial.coe_mul, Polynomial.coe_pow, ← hN]
    change (d : PowerSeries ℚ) ^ 4 * seriesTaylorCoeff F k =
      (d : PowerSeries ℚ) ^ (3 - k) *
        ((d : PowerSeries ℚ) ^ (k + 1) * seriesTaylorCoeff F k)
    rw [← mul_assoc, ← pow_add, show 3 - k + (k + 1) = 4 by omega]
  obtain ⟨N0, h0⟩ := hN 0 (by decide)
  obtain ⟨N1, h1⟩ := hN 1 (by decide)
  obtain ⟨N2, h2⟩ := hN 2 (by decide)
  obtain ⟨N3, h3⟩ := hN 3 (by decide)
  refine ⟨d ^ 4 + (1 - X) * (-N0 + N1 - N2 + 2 * N3), ?_⟩
  rw [spherePolynomialValueSeries_eq_taylor, ← constantOneSeries_eq_inv]
  change (((1 - X) * d ^ 4 : Polynomial ℚ) : PowerSeries ℚ) *
      (PowerSeries.mk (fun _ => 1) - seriesTaylorCoeff F 0 + seriesTaylorCoeff F 1 -
        seriesTaylorCoeff F 2 + 2 * seriesTaylorCoeff F 3) = _
  push_cast
  calc
    _ = (d : PowerSeries ℚ) ^ 4 * ((1 - PowerSeries.X) * PowerSeries.mk (fun _ => 1)) +
        (1 - PowerSeries.X) * (-((d : PowerSeries ℚ) ^ 4 * seriesTaylorCoeff F 0) +
          (d : PowerSeries ℚ) ^ 4 * seriesTaylorCoeff F 1 -
          (d : PowerSeries ℚ) ^ 4 * seriesTaylorCoeff F 2 +
          2 * ((d : PowerSeries ℚ) ^ 4 * seriesTaylorCoeff F 3)) := by ring
    _ = _ := by
      rw [one_sub_X_mul_constantOneSeries, mul_one, h0, h1, h2, h3]
      have htwo : (((2 : Polynomial ℚ) : PowerSeries ℚ)) = 2 :=
        map_ofNat Polynomial.coeToPowerSeries.ringHom 2
      rw [htwo]

/-- The coefficientwise sphere-count functional for a rational enumerator has
an explicit common denominator. -/
theorem spherePolynomialValueSeries_mul_denominator {I : ℕ → Polynomial ℚ}
    {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) * PowerSeries.mk I = P) :
    ∃ N : Polynomial ℚ, (((1 - X) * (specializeSeriesDenominator Q) ^ 4 : Polynomial ℚ) :
      PowerSeries ℚ) * PowerSeries.mk (fun n => faceSpherePolynomialValue (I n)) = N := by
  simpa only [polynomialTaylorCoeff_zero] using
    spherePolynomialValueSeries_mul_first_denominator h 0 (fun j hj => by omega)

private theorem polynomialTaylorCoeff_exists_ne_zero {Q : Polynomial (Polynomial ℚ)}
    (hQ : Q ≠ 0) : ∃ r, polynomialTaylorCoeff Q r ≠ 0 := by
  by_contra! h
  apply hQ
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  apply (Polynomial.taylorEquiv (1 : ℚ)).injective
  change taylor 1 (Q.coeff n) = taylor 1 ((0 : Polynomial (Polynomial ℚ)).coeff n)
  rw [coeff_zero, map_zero]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [← polynomialTaylorCoeff_coeff, h k, coeff_zero, coeff_zero]

/-- Every rational enumerator series gives a rational sphere-count series,
including cases where its given denominator vanishes at the marking value one. -/
theorem spherePolynomialValueSeries_isRational {I : ℕ → Polynomial ℚ}
    {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) * PowerSeries.mk I = P) (hQ : Q ≠ 0) :
    ∃ D N : Polynomial ℚ, D ≠ 0 ∧
      (D : PowerSeries ℚ) * PowerSeries.mk (fun n => faceSpherePolynomialValue (I n)) = N := by
  classical
  have hex := polynomialTaylorCoeff_exists_ne_zero hQ
  let r := Nat.find hex
  have hr : polynomialTaylorCoeff Q r ≠ 0 := Nat.find_spec hex
  have hz (j : ℕ) (hj : j < r) : polynomialTaylorCoeff Q j = 0 := by
    by_contra hj'
    exact Nat.find_min hex hj hj'
  obtain ⟨N, hN⟩ := spherePolynomialValueSeries_mul_first_denominator h r hz
  have hlin : (1 - X : Polynomial ℚ) ≠ 0 := by
    intro he
    have hc := congrArg (Polynomial.eval (0 : ℚ)) he
    simp at hc
  exact ⟨(1 - X) * (polynomialTaylorCoeff Q r) ^ 4, N, mul_ne_zero hlin (pow_ne_zero 4 hr), hN⟩

theorem rationalFamily_graphSphereSeries_eq_taylor {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) :
    let F := PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (G n)))
    PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
      (1 - PowerSeries.X)⁻¹ - seriesTaylorCoeff F 0 + seriesTaylorCoeff F 1 -
        seriesTaylorCoeff F 2 + 2 * seriesTaylorCoeff F 3 := by
  simpa only [explicitGlobalSphereCount_graphIndependence_eq_polynomial] using
    spherePolynomialValueSeries_eq_taylor (fun n => faceEnumerator (graphIndependenceFamily (G n)))

theorem rationalFamily_graphSphereSeries_isRational {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (G n))) = P)
    (hQ : Q ≠ 0) :
    ∃ D N : Polynomial ℚ, D ≠ 0 ∧
      (D : PowerSeries ℚ) *
        PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
          N := by
  simpa only [explicitGlobalSphereCount_graphIndependence_eq_polynomial] using
    spherePolynomialValueSeries_isRational h hQ

/-- The denominator bound for the generating series of the actual graph sphere counts. -/
theorem rationalFamily_graphSphereSeries_mul_denominator {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (G n))) = P) :
    ∃ N : Polynomial ℚ, (((1 - X) * (specializeSeriesDenominator Q) ^ 4 : Polynomial ℚ) :
      PowerSeries ℚ) *
        PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
          N := by
  simpa only [explicitGlobalSphereCount_graphIndependence_eq_polynomial] using
    spherePolynomialValueSeries_mul_denominator h

/-- For a denominator regular at (0,1), the sphere series is its formal polynomial
quotient with denominator (1 - x) times the fourth power of the specialization. -/
theorem rationalFamily_graphSphereSeries_eq_quotient {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (G n))) = P)
    (hQ : (Q.coeff 0).eval 1 ≠ 0) :
    ∃ N : Polynomial ℚ,
      PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
        (N : PowerSeries ℚ) *
          (((1 - X) * (specializeSeriesDenominator Q) ^ 4 : Polynomial ℚ) : PowerSeries ℚ)⁻¹ := by
  obtain ⟨N, hN⟩ := rationalFamily_graphSphereSeries_mul_denominator G h
  refine ⟨N, (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr (by rwa [mul_comm])⟩
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_sub, eval_one, eval_X, sub_zero, one_mul, eval_pow]
  rw [← Polynomial.coeff_zero_eq_eval_zero, specializeSeriesDenominator, Polynomial.coeff_map]
  exact pow_ne_zero 4 hQ

/-- A reduced denominator divides the explicit fourth-power bound. -/
theorem rationalFamily_graphSphereSeries_reduced_denominator_dvd {V : ℕ → Type*}
    [∀ n, LinearOrder (V n)] [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) *
      PowerSeries.mk (fun n => faceEnumerator (graphIndependenceFamily (G n))) = P)
    {P' Q' : Polynomial ℚ} (hcop : IsCoprime P' Q')
    (hquot : (Q' : PowerSeries ℚ) *
      PowerSeries.mk (fun n => (explicitGlobalSphereCount (graphIndependenceFamily (G n)) : ℚ)) =
        P') :
    Q' ∣ (1 - X) * (specializeSeriesDenominator Q) ^ 4 := by
  obtain ⟨N, hN⟩ := rationalFamily_graphSphereSeries_mul_denominator G h
  exact reduced_denominator_dvd hcop hquot hN

theorem polynomialTaylorCoeff_add (P Q : Polynomial (Polynomial ℚ)) (k : ℕ) :
    polynomialTaylorCoeff (P + Q) k = polynomialTaylorCoeff P k + polynomialTaylorCoeff Q k :=
  map_add (polynomialTaylorCoeffLinear k) P Q

theorem polynomialTaylorCoeff_sub (P Q : Polynomial (Polynomial ℚ)) (k : ℕ) :
    polynomialTaylorCoeff (P - Q) k = polynomialTaylorCoeff P k - polynomialTaylorCoeff Q k :=
  map_sub (polynomialTaylorCoeffLinear k) P Q

theorem polynomialTaylorCoeff_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℚ)) (k : ℕ) :
    polynomialTaylorCoeff (∑ i ∈ s, f i) k = ∑ i ∈ s, polynomialTaylorCoeff (f i) k :=
  map_sum (polynomialTaylorCoeffLinear k) f s

theorem polynomialTaylorCoeff_monomial (j k : ℕ) (a : Polynomial ℚ) :
    polynomialTaylorCoeff (monomial j a) k = monomial j ((taylor 1 a).coeff k) := by
  ext n
  by_cases h : j = n <;> simp [polynomialTaylorCoeff_coeff, coeff_monomial, h]

/-- The explicit numerator of the sphere-count functional for a bivariate
enumerator quotient. Each successive numerator clears one further power of q₀. -/
noncomputable def sphereSeriesNumerator (P Q : Polynomial (Polynomial ℚ)) : Polynomial ℚ :=
  let p := polynomialTaylorCoeff P
  let q := polynomialTaylorCoeff Q
  let d := q 0
  let N₀ := p 0
  let N₁ := d * p 1 - q 1 * N₀
  let N₂ := d ^ 2 * p 2 - q 1 * N₁ - d * q 2 * N₀
  let N₃ := d ^ 3 * p 3 - q 1 * N₂ - d * q 2 * N₁ - d ^ 2 * q 3 * N₀
  d ^ 4 + (1 - X) * (-(d ^ 3 * N₀) + d ^ 2 * N₁ - d * N₂ + 2 * N₃)

set_option maxHeartbeats 600000 in
theorem spherePolynomialValueSeries_mul_exact_denominator {I : ℕ → Polynomial ℚ}
    {P Q : Polynomial (Polynomial ℚ)}
    (h : (Q : PowerSeries (Polynomial ℚ)) * PowerSeries.mk I = P) :
    (((1 - X) * (polynomialTaylorCoeff Q 0) ^ 4 : Polynomial ℚ) : PowerSeries ℚ) *
      PowerSeries.mk (fun n => faceSpherePolynomialValue (I n)) =
      (sphereSeriesNumerator P Q : PowerSeries ℚ) := by
  let p (i : ℕ) := (polynomialTaylorCoeff P i : PowerSeries ℚ)
  let q (i : ℕ) := (polynomialTaylorCoeff Q i : PowerSeries ℚ)
  let f (i : ℕ) := seriesTaylorCoeff (PowerSeries.mk I) i
  have he (k : ℕ) : (∑ i ∈ range (k + 1), q i * f (k - i)) = p k := by
    have hh := seriesTaylorCoeff_mul_shifted Q (PowerSeries.mk I) 0 k (fun j hj => by omega)
    rw [zero_add, h, seriesTaylorCoeff_coe] at hh
    simpa only [zero_add] using hh.symm
  have h0 : q 0 * f 0 = p 0 := by simpa [Finset.sum_range_succ] using he 0
  have h1 : q 0 * f 1 + q 1 * f 0 = p 1 := by simpa [Finset.sum_range_succ] using he 1
  have h2 : q 0 * f 2 + q 1 * f 1 + q 2 * f 0 = p 2 := by
    simpa [Finset.sum_range_succ] using he 2
  have h3 : q 0 * f 3 + q 1 * f 2 + q 2 * f 1 + q 3 * f 0 = p 3 := by
    simpa [Finset.sum_range_succ] using he 3
  let d := q 0
  let N₀ := p 0
  let N₁ := d * p 1 - q 1 * N₀
  let N₂ := d ^ 2 * p 2 - q 1 * N₁ - d * q 2 * N₀
  let N₃ := d ^ 3 * p 3 - q 1 * N₂ - d * q 2 * N₁ - d ^ 2 * q 3 * N₀
  have g₁ : d ^ 2 * f 1 = N₁ := by
    dsimp only [N₁, N₀, d]
    linear_combination q 0 * h1 - q 1 * h0
  have g₂ : d ^ 3 * f 2 = N₂ := by
    dsimp only [N₂, N₀, d]
    change q 0 ^ 2 * f 1 = N₁ at g₁
    linear_combination q 0 ^ 2 * h2 - q 1 * g₁ - q 0 * q 2 * h0
  have g₃ : d ^ 4 * f 3 = N₃ := by
    dsimp only [N₃, N₀, d]
    change q 0 ^ 3 * f 2 = N₂ at g₂
    change q 0 ^ 2 * f 1 = N₁ at g₁
    linear_combination q 0 ^ 3 * h3 - q 1 * g₂ - q 0 * q 2 * g₁ - q 0 ^ 2 * q 3 * h0
  rw [spherePolynomialValueSeries_eq_taylor, ← constantOneSeries_eq_inv]
  simp only [sphereSeriesNumerator, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_neg]
  have htwo : (((2 : Polynomial ℚ) : PowerSeries ℚ)) = 2 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  rw [htwo]
  change ((1 - PowerSeries.X) * d ^ 4) *
      (PowerSeries.mk (fun _ => 1) - f 0 + f 1 - f 2 + 2 * f 3) =
    d ^ 4 + (1 - PowerSeries.X) * (-(d ^ 3 * N₀) + d ^ 2 * N₁ - d * N₂ + 2 * N₃)
  calc
    _ = d ^ 4 * ((1 - PowerSeries.X) * PowerSeries.mk (fun _ => 1)) +
        (1 - PowerSeries.X) * (-(d ^ 3 * (d * f 0)) + d ^ 2 * (d ^ 2 * f 1) -
          d * (d ^ 3 * f 2) + 2 * (d ^ 4 * f 3)) := by ring
    _ = _ := by
      change d * f 0 = N₀ at h0
      rw [one_sub_X_mul_constantOneSeries, mul_one, h0, g₁, g₂, g₃]

end DaisyRips
