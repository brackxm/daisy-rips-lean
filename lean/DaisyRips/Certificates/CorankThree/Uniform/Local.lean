/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.Uniform.Cubic

open Finset
open scoped Classical

namespace DaisyRips
noncomputable section

private theorem uniformNearScalar (r : ℕ) (h₁ : 1≤r) (h₂ : r≤10) :
    let x := (r:ℚ)
    let B := (1+x/42)^3/(2:ℚ)^r
    B≤1 ∧ B≤2*(1-x/40)/(x+2) ∧
      B≤(1-x/40)/(x+1)+x/(x+1)*(1/(2:ℚ)^(r+1)-1/(2:ℚ)^37) ∧
      0≤1/(2:ℚ)^(r+1)-1/(2:ℚ)^37 := by
  interval_cases r <;> norm_num

private theorem uniformFarProd (r : ℕ) (h : 11≤r) :
    (4:ℚ)*((r:ℚ)+1)*((r:ℚ)+2) ≤ (2:ℚ)^r := by
  induction r, h using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ, Nat.cast_succ]
    have hr' : (1:ℚ)≤r := by exact_mod_cast (show 1≤r by omega)
    nlinarith only [ih, sq_nonneg (r:ℚ),
      mul_nonneg (show 0≤(r:ℚ)+2 by positivity) (show 0≤(r:ℚ)-1 by linarith)]

private theorem uniformFarScalar (r : ℕ) (h : 11≤r) :
    (8:ℚ)/(2:ℚ)^r ≤ 1 ∧ (8:ℚ)/(2:ℚ)^r ≤ 2/(((r:ℚ)+1)*((r:ℚ)+2)) := by
  have hR := uniformFarProd r h
  constructor
  · apply (div_le_one (by positivity)).2
    have hr : (0:ℚ)≤r := by positivity
    nlinarith [sq_nonneg (r:ℚ)]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith only [hR]

private theorem uniformVnorm_upper (ell A u r : ℕ) (hA : 40≤A) (hr : r≤A)
    {D : ℚ} (hD : corankThreeUniformQ ell A u r ≤ D*corankThreeUniformQ ell A u 0)
    (hB : D/(2:ℚ)^r ≤ 1) :
    corankThreeUniformVnorm ell A u (A-r) ≤
      (D/(2:ℚ)^r) * corankThreeUniformVnorm ell A u A := by
  let q := corankThreeUniformQ ell A u
  have hQ : 0≤q A := (corankThreeUniformQ_pos ell A u hA (by positivity)).le
  have hp : (2:ℚ)^(A-r)=(2:ℚ)^A/(2:ℚ)^r := by
    apply (eq_div_iff (by positivity : (2:ℚ)^r≠0)).2
    rw [← pow_add, Nat.sub_add_cancel hr]
  have ht : (A:ℚ)-((A-r:ℕ):ℚ)=(r:ℚ) := by rw [Nat.cast_sub hr]; ring
  unfold corankThreeUniformVnorm
  rw [ht,sub_self]
  calc
    _ ≤ (2:ℚ)^(A-r)*(D*q 0)-q A := by
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hD (by positivity)) _
    _ = (D/(2:ℚ)^r)*((2:ℚ)^A*q 0)-q A := by rw [hp]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hB hQ]

/-- At every mass deficit, the normalized point potential is bounded
by the exponential ratio times the full-cap potential. -/
theorem corankThreeUniformVnorm_mass_deficit_upper (ell A u r : ℕ) (hA : 40 ≤ A) (hr : r ≤ A) :
    corankThreeUniformVnorm ell A u (A - r) ≤
      ((1 + (r : ℚ) / ((A : ℚ) + 2))^3 / (2 : ℚ)^r) * corankThreeUniformVnorm ell A u A := by
  let L : ℚ := (A : ℚ) + 2
  have hL : (42 : ℚ) ≤ L := by
    have h : (40 : ℚ) ≤ A := by exact_mod_cast hA
    dsimp only [L]
    linarith only [h]
  apply uniformVnorm_upper ell A u r hA hr
  · have hq := corankThreeUniformQ_ratio ell A u hA (x := 0) (d := r) (by norm_num) (by positivity)
    simpa only [zero_add, add_zero, mul_comm] using hq
  · apply (div_le_one (by positivity)).mpr
    change (1 + (r : ℚ) / L)^3 ≤ (2 : ℚ)^r
    by_cases h : 3 ≤ r
    · have hA' : (r : ℚ) ≤ A := by exact_mod_cast hr
      have hR : (r : ℚ) / L ≤ 1 := (div_le_one (by linarith)).mpr (by dsimp only [L]; linarith)
      calc
        _ ≤ (2 : ℚ)^3 := by gcongr; linarith only [hR]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h
    · have hsmall : (1 + (r : ℚ) / 42)^3 ≤ (2 : ℚ)^r := by interval_cases r <;> norm_num
      calc
        _ ≤ (1 + (r : ℚ) / 42)^3 := by gcongr
        _ ≤ _ := hsmall

theorem corankThreeUniformVnorm_near_lower (ell A u r : ℕ) (hA : 40≤A) (hr : r≤11) :
    (1/(2:ℚ)^(r+1)-1/(2:ℚ)^37) * corankThreeUniformVnorm ell A u A ≤
      corankThreeUniformVnorm ell A u (A-(r+1)) := by
  let q := corankThreeUniformQ ell A u
  let U := (2:ℚ)^A*q 0
  have hQ : 0<q 0 := corankThreeUniformQ_pos ell A u hA (by norm_num)
  have hp : (2:ℚ)^(A-(r+1))=(2:ℚ)^A/(2:ℚ)^(r+1) := by
    apply (eq_div_iff (by positivity : (2:ℚ)^(r+1)≠0)).2
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ht : (A:ℚ)-((A-(r+1):ℕ):ℚ)=((r+1:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega)]; ring
  have hQle : q A ≤ U/(2:ℚ)^37 := by
    have hh : (2:ℚ)^40≤(2:ℚ)^A := pow_le_pow_right₀ (by norm_num) hA
    have hq := (corankThreeUniformQ_A_lt ell A u hA).le
    have he : (2:ℚ)^40/(2:ℚ)^37=8 := by norm_num
    have hh' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh (by positivity : 0≤(2:ℚ)^37)) hQ.le
    rw [he] at hh'
    exact hq.trans (by dsimp [U]; linarith only [hh',
      show (2:ℚ)^A/(2:ℚ)^37*q 0=(2:ℚ)^A*q 0/(2:ℚ)^37 by ring])
  have hcoef : 0≤1/(2:ℚ)^(r+1)-1/(2:ℚ)^37 := sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hqm : q 0≤q (r+1:ℕ) :=
    corankThreeUniformQ_mono ell A u hA (by norm_num) (by positivity)
  calc
    _ ≤ (1/(2:ℚ)^(r+1)-1/(2:ℚ)^37)*U :=
      mul_le_mul_of_nonneg_left (corankThreeUniformVnorm_A_le ell A u hA) hcoef
    _ = U/(2:ℚ)^(r+1)-U/(2:ℚ)^37 := by ring
    _ ≤ U/(2:ℚ)^(r+1)-q A := by linarith only [hQle]
    _ = (2:ℚ)^(A-(r+1))*q 0-q A := by rw [hp]; dsimp [U]; ring
    _ ≤ _ := by
      unfold corankThreeUniformVnorm
      rw [ht]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hqm (by positivity)) _

private theorem uniformOtherMass_ge {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    (hS : 2≤S.card) (ha : ∀ i∈S, 0<a i) {i : ι} (hi : i∈S) :
    a i+1 ≤ ∑ j∈S, a j := by
  obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne (s:=S) (by omega) i
  have hp : ({i,j}:Finset ι)⊆S :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  have hm := Finset.sum_le_sum_of_subset hp (f:=a)
  simp [hji.symm] at hm
  have hjp := ha j hj
  omega

theorem corankThreeUniform_pointCharge_lower {ι : Type*} (A s r k : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hAr : A=s+r) (hk : 0<k) (hs : ∑ i∈S, a i=s)
    (ha : ∀ i∈S, a i+k≤s) :
    (k:ℚ)*s/((r:ℚ)+k) ≤
      ∑ i∈S, (a i:ℚ)*((s:ℚ)-a i)/((A:ℚ)-a i) := by
  have hAr' : (A:ℚ)=(s:ℚ)+r := by exact_mod_cast hAr
  have hsum : (∑ i∈S, (a i:ℚ))=(s:ℚ) := by exact_mod_cast hs
  have hkp : (0:ℚ)<k := by exact_mod_cast hk
  calc
    _ = (∑ i∈S, (a i:ℚ)*((k:ℚ)/((r:ℚ)+k))) := by
      rw [←Finset.sum_mul,hsum]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hx : (k:ℚ)≤(s:ℚ)-a i := by
        have hh : (a i:ℚ)+k≤s := by exact_mod_cast ha i hi
        linarith
      have hd : (0:ℚ)<(A:ℚ)-a i := by linarith [show (0:ℚ)≤r by positivity]
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ (by positivity) hd).2
      rw [hAr']
      nlinarith only [mul_nonneg (show (0:ℚ)≤r by positivity)
        (show 0≤(s:ℚ)-a i-k by linarith)]

theorem corankThreeUniform_sigma_nonneg {ι : Type*} (S : Finset ι) (a : ι → ℕ) :
    0≤(2:ℚ)^(∑ i∈S,a i)-1-∑ i∈S, ((2:ℚ)^(a i)-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, pow_add]
    have hp (x : ℕ) : (1:ℚ)≤(2:ℚ)^x := one_le_pow₀ (by norm_num)
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr (hp (a i)))
      (sub_nonneg.mpr (hp (∑ j∈S,a j)))]

/-- Uniform local inequality with no prices. The two-point cases are included:
far below the cap one unit of other mass suffices, while near the cap a point
carrying all but one unit pays for the only possible loss of one unit. -/
theorem corankThreeUniform_local_core {ι : Type*} (ell A u s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40≤A) (hsA : s<A) (hS : 2≤S.card)
    (hs : ∑ i∈S,a i=s) (ha : ∀ i∈S, 0<a i) :
    let V := corankThreeUniformVnorm ell A u
    (V A/A)*(∑ i∈S, (a i:ℚ)*((s:ℚ)-a i)/((A:ℚ)-a i)) -
      V s + ((A:ℚ)-s)*(∑ i∈S, V (a i)/((A:ℚ)-a i)) ≥ 0 := by
  let V := corankThreeUniformVnorm ell A u
  let r := A-s
  let P := ∑ i∈S, (a i:ℚ)*((s:ℚ)-a i)/((A:ℚ)-a i)
  let T := ∑ i∈S, V (a i)/((A:ℚ)-a i)
  change (V A/A)*P-V s+((A:ℚ)-s)*T≥0
  have hAp : (0:ℚ)<A := by exact_mod_cast (show 0<A by omega)
  have hVA : 0<V A := corankThreeUniformVnorm_pos ell A u A hA (by omega) le_rfl
  have hr : 1≤r := by omega
  have hrA : r≤A := by omega
  have hAr : A=s+r := by omega
  have hAr' : (A:ℚ)=(s:ℚ)+r := by exact_mod_cast hAr
  have hrd : (A:ℚ)-s=(r:ℚ) := by linarith
  have hrp : (0:ℚ)<r := by exact_mod_cast hr
  have hs' : 2≤s := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    have hh := uniformOtherMass_ge S a hS ha hi
    rw [hs] at hh
    have h := ha i hi
    omega
  have hsp : (2:ℚ)≤s := by exact_mod_cast hs'
  have hOther (i : ι) (hi : i∈S) : a i+1≤s := by rw [← hs]; exact uniformOtherMass_ge S a hS ha hi
  have hai (i : ι) (hi : i∈S) : a i<A := by have hh := hOther i hi; omega
  have hT (i : ι) (hi : i∈S) : 0≤V (a i)/((A:ℚ)-a i) := by
    exact div_nonneg (corankThreeUniformVnorm_pos ell A u (a i) hA (ha i hi) (hai i hi).le).le
      (sub_nonneg.mpr (by exact_mod_cast (hai i hi).le))
  have hT₀ : 0≤T := Finset.sum_nonneg hT
  have hP (k : ℕ) (hk : 0<k) (h : ∀ i∈S, a i+k≤s) :
      (k:ℚ)*((s:ℚ)/A)/((r:ℚ)+k) ≤ P/A := by
    calc
      _ = (((k:ℚ)*s)/((r:ℚ)+k))/A := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (corankThreeUniform_pointCharge_lower A s r k S a hAr hk hs h) hAp.le
  have hsz : A-r=s := by omega
  rw [hrd, show V A/A*P = P/A*V A by ring]
  by_cases hfar : 11≤r
  · have ⟨hb, hb'⟩ := uniformFarScalar r hfar
    have hq := (corankThreeUniformQ_mono ell A u hA (x:=r) (y:=A) (by positivity)
      (by exact_mod_cast hrA)).trans (corankThreeUniformQ_A_lt ell A u hA).le
    have hV := uniformVnorm_upper ell A u r hA hrA hq hb
    rw [hsz] at hV
    change V s≤((8:ℚ)/(2:ℚ)^r)*V A at hV
    have hsfrac : (2:ℚ)/((r:ℚ)+2)≤(s:ℚ)/A := by
      apply (div_le_div_iff₀ (by positivity) hAp).2
      rw [hAr']
      nlinarith only [mul_nonneg hrp.le (show 0≤(s:ℚ)-2 by linarith)]
    have hm : (8:ℚ)/(2:ℚ)^r ≤ P/A := by
      apply hb'.trans
      calc
        _ = (2/((r:ℚ)+2))/((r:ℚ)+1) := by rw [div_div, mul_comm ((r:ℚ)+2)]
        _ ≤ ((s:ℚ)/A)/((r:ℚ)+1) := div_le_div_of_nonneg_right hsfrac (by positivity)
        _ ≤ _ := by simpa using hP 1 (by decide) hOther
    have h₁ := mul_le_mul_of_nonneg_right hm hVA.le
    linarith only [h₁,hV,mul_nonneg hrp.le hT₀]
  · have hnear : r≤10 := by omega
    obtain ⟨hB,hB₂,hB₁,hB₀⟩ := uniformNearScalar r hr hnear
    let D : ℚ := (1+(r:ℚ)/42)^3
    let B : ℚ := D/(2:ℚ)^r
    let E : ℚ := 1/(2:ℚ)^(r+1)-1/(2:ℚ)^37
    have hAr40 : (40:ℚ)≤A := by exact_mod_cast hA
    have hq := corankThreeUniformQ_ratio ell A u hA (x:=0) (d:=r) (by norm_num) (by positivity)
    simp only [zero_add,add_zero] at hq
    have hD : corankThreeUniformQ ell A u r ≤ D*corankThreeUniformQ ell A u 0 := by
      rw [mul_comm D]
      apply hq.trans
      apply mul_le_mul_of_nonneg_left _ (corankThreeUniformQ_pos ell A u hA (by norm_num)).le
      dsimp [D]
      have hh : (r:ℚ)/((A:ℚ)+2)≤(r:ℚ)/42 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      gcongr
    have hV := uniformVnorm_upper ell A u r hA hrA hD hB
    rw [hsz] at hV
    change V s≤B*V A at hV
    have hsfrac : 1-(r:ℚ)/40≤(s:ℚ)/A := by
      have hh : (r:ℚ)/A≤(r:ℚ)/40 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hAr40
      have he : (s:ℚ)/A=1-(r:ℚ)/A := by field_simp; linarith
      linarith
    by_cases hTwo : ∀ i∈S, a i+2≤s
    · have hm : B≤P/A := by
        apply hB₂.trans
        calc
          _ ≤ (2:ℚ)*((s:ℚ)/A)/((r:ℚ)+2) := by gcongr
          _ ≤ _ := hP 2 (by decide) hTwo
      have hh := mul_le_mul_of_nonneg_right hm hVA.le
      linarith only [hV,hh,mul_nonneg hrp.le hT₀]
    · push Not at hTwo
      obtain ⟨i,hi,hi₂⟩ := hTwo
      have hz : a i=A-(r+1) := by have hh := hOther i hi; omega
      have hd : (A:ℚ)-(a i:ℚ)=(r:ℚ)+1 := by rw [hz,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; ring
      have hR : E*V A ≤ V (a i) := by rw [hz]; exact corankThreeUniformVnorm_near_lower ell A u r hA (hnear.trans (by decide))
      have hsingle : E*V A/((r:ℚ)+1)≤T := by
        calc
          _ ≤ V (a i)/((r:ℚ)+1) := div_le_div_of_nonneg_right hR (by positivity)
          _ = V (a i)/((A:ℚ)-a i) := by rw [hd]
          _ ≤ T := Finset.single_le_sum hT hi
      have hm : B≤P/A+(r:ℚ)/((r:ℚ)+1)*E := by
        apply hB₁.trans
        apply add_le_add_left
        calc
          _ ≤ ((s:ℚ)/A)/((r:ℚ)+1) := div_le_div_of_nonneg_right hsfrac (by positivity)
          _ ≤ _ := by simpa using hP 1 (by decide) hOther
      have hh₁ := mul_le_mul_of_nonneg_right hm hVA.le
      have hh₂ := mul_le_mul_of_nonneg_left hsingle hrp.le
      have h₃ : B*V A≤P/A*V A+(r:ℚ)*T := calc
        _ ≤ (P/A+(r:ℚ)/((r:ℚ)+1)*E)*V A := hh₁
        _ = P/A*V A+(r:ℚ)*(E*V A/((r:ℚ)+1)) := by ring
        _ ≤ _ := add_le_add_right hh₂ _
      linarith only [hV,h₃]

/-- The actual weighted line value dominates the unpriced reference
potential for every admissible line at caps at least forty. -/
theorem corankThreeUniform_linePotential_le {ι : Type*} (ell A u : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40≤A) (hS : 2≤S.card)
    (hs : (∑ i∈S,a i)≤A) (ha : ∀ i∈S, 0<a i) :
    corankThreeUniformLinePotential (ell+A+(u+4)) ell A S a ≤
      matroidWeightedLineValue (ell+A+(u+4)) ell S a := by
  let s := ∑ i∈S,a i
  let n := ell+A+(u+4)
  have hw (i : ι) (hi : i∈S) : a i<A := by
    have h := uniformOtherMass_ge S a hS ha hi
    omega
  rcases hs.eq_or_lt with h | h
  · exact (corankThreeUniform_full_mass n ell A S a h (by omega) hw).ge
  · have hd := corankThreeUniform_line_defect n ell A s S a rfl (by omega) hw
    have hx := corankThreeUniform_local_core ell A u s S a hA h hS rfl ha
    dsimp only [n] at hd
    simp_rw [corankThreeUniformV_eq, mul_div_assoc, ←Finset.mul_sum] at hd
    apply sub_nonneg.mp
    rw [hd]
    have hn : ((n-ell-A-1).choose 3:ℚ)≤((n-ell-s-1).choose 3:ℚ) := by
      exact_mod_cast Nat.choose_le_choose 3 (show n-ell-A-1≤n-ell-s-1 by omega)
    have hsig : 0≤(2:ℚ)^s-1-∑ i∈S, ((2:ℚ)^(a i)-1) := corankThreeUniform_sigma_nonneg S a
    have hc := mul_nonneg (mul_nonneg (show 0≤(2:ℚ)^ell by positivity) (sub_nonneg.mpr hn)) hsig
    have hh := mul_nonneg (corankThreeUniformScale_pos ell).le hx
    dsimp only [n] at hc
    simp only [mul_div_assoc] at hh
    nlinarith only [hc,hh]

end
end DaisyRips
