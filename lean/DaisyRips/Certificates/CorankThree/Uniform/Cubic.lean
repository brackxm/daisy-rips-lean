/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.Uniform.Scalar

open Finset
open scoped Classical

namespace DaisyRips
noncomputable section

/-- The constant cubic subtracted from the flat potential. -/
def corankThreeUniformC (u : ℕ) : ℚ := 4*((u:ℚ)+1)*((u:ℚ)+2)*((u:ℚ)+3)

private def uniformX (ell A u : ℕ) : ℚ := (ell:ℚ)+A+2*(u:ℚ)+5
private def uniformC₀ (ell A u : ℕ) : ℚ :=
  let X := uniformX ell A u
  X^3+3*X^2-(6*(u:ℚ)+16)*X-corankThreeUniformC u
private def uniformC₁ (ell A u : ℕ) : ℚ := 3*(uniformX ell A u)^2-6*(u:ℚ)-16
private def uniformC₂ (ell A u : ℕ) : ℚ := 3*(uniformX ell A u-1)

/-- The cubic `Q` in the mass deficit variable. -/
def corankThreeUniformQ (ell A u : ℕ) (d : ℚ) : ℚ :=
  d^3 + uniformC₂ ell A u*d^2 + uniformC₁ ell A u*d + uniformC₀ ell A u

private theorem uniformCubic_coeffs (ell A u : ℕ) (hA : 40 ≤ A) :
    let L := (A : ℚ)+2
    let c₀ := uniformC₀ ell A u
    let c₁ := uniformC₁ ell A u
    let c₂ := uniformC₂ ell A u
    0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ L*c₁ ≤ 3*c₀ ∧ L*c₂ ≤ c₁ ∧ 3*L ≤ c₂ := by
  let L := (A:ℚ)+2
  let X := uniformX ell A u
  let C := corankThreeUniformC u
  let c₀ := uniformC₀ ell A u
  let c₁ := uniformC₁ ell A u
  let c₂ := uniformC₂ ell A u
  change 0<c₀ ∧ 0<c₁ ∧ 0<c₂ ∧ L*c₁≤3*c₀ ∧ L*c₂≤c₁ ∧ 3*L≤c₂
  have hL : 42≤L := by
    have hh : (40:ℚ)≤A := by exact_mod_cast hA
    dsimp [L]
    linarith
  have hXL : X ≥ L + 2*(u:ℚ)+3 := by
    have hh : (0:ℚ)≤ell := by positivity
    dsimp [X, uniformX, L]
    linarith
  have hX : 45+2*(u:ℚ) ≤ X := by linarith
  have hXp : 0 < X := by linarith [show (0:ℚ)≤u by positivity]
  have hU (j : ℚ) (hj : j ≤ 2) : 2*((u:ℚ)+j) ≤ X := by linarith
  have hC : C ≤ X^2*((u:ℚ)+3) := by
    calc
      C = (2*((u:ℚ)+1))*(2*((u:ℚ)+2))*((u:ℚ)+3) := by dsimp [C, corankThreeUniformC]; ring
      _ ≤ X*X*((u:ℚ)+3) := by gcongr <;> apply hU <;> norm_num
      _ = _ := by ring
  have hXL' : 2*((u:ℚ)+3) ≤ X-L+3 := by linarith
  have hM := mul_le_mul_of_nonneg_left hXL' (show 0≤3*X^2 by positivity)
  have hM' := mul_le_mul_of_nonneg_left (show 3*X-L ≤ 3*X by linarith)
    (show 0 ≤ 6*(u:ℚ)+16 by positivity)
  have hx : 6*(u:ℚ)+16 < X*((u:ℚ)+3) := by
    have hx₁ := mul_le_mul_of_nonneg_right (show 45≤X by linarith [show (0:ℚ)≤u by positivity])
      (show 0≤(u:ℚ)+3 by positivity)
    linarith [show (0:ℚ)≤u by positivity]
  have hd₀ : 0 < 3*c₀-L*c₁ := by
    have hx₂ := mul_lt_mul_of_pos_left hx (show 0<3*X by positivity)
    change 0 < 3*(X^3+3*X^2-(6*(u:ℚ)+16)*X-C)-L*(3*X^2-6*(u:ℚ)-16)
    nlinarith only [show
        3*(X^3+3*X^2-(6*(u:ℚ)+16)*X-C)-L*(3*X^2-6*(u:ℚ)-16) =
          3*X^2*(X-L+3)-(6*(u:ℚ)+16)*(3*X-L)-3*C by ring,
      hM, hM', hC, hx₂]
  have hd₂ : 3*L ≤ c₂ := by
    change 3*L ≤ 3*(X-1)
    linarith [show (0:ℚ)≤u by positivity]
  have hc₂ : 0<c₂ := by linarith
  have hd₁ : L*c₂ ≤ c₁ := by
    have h₁ : 2*(u:ℚ)+3 ≤ X-L := by linarith
    have h₂ : 2*(u:ℚ)+3 ≤ X*(X-L) := by
      exact h₁.trans (by
        simpa using mul_le_mul_of_nonneg_right (show 1 ≤ X by linarith)
          (show 0 ≤ X-L by linarith [show (0:ℚ)≤u by positivity]))
    change L* (3*(X-1)) ≤ 3*X^2-6*(u:ℚ)-16
    nlinarith only [h₂, hL]
  have hc₁ : 0<c₁ := lt_of_lt_of_le (mul_pos (by linarith) hc₂) hd₁
  have hc₀ : 0<c₀ := by linarith [mul_pos (show 0<L by linarith) hc₁]
  exact ⟨hc₀,hc₁,hc₂,by linarith,hd₁,hd₂⟩

theorem corankThreeUniformQ_pos (ell A u : ℕ) (hA : 40 ≤ A) {d : ℚ}
    (hd : 0 ≤ d) : 0 < corankThreeUniformQ ell A u d := by
  obtain ⟨h₀,h₁,h₂,_,_,_⟩ := uniformCubic_coeffs ell A u hA
  unfold corankThreeUniformQ
  positivity

theorem corankThreeUniformQ_mono (ell A u : ℕ) (hA : 40 ≤ A) {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    corankThreeUniformQ ell A u x ≤ corankThreeUniformQ ell A u y := by
  have hy := hx.trans hxy
  obtain ⟨h₀,h₁,h₂,_,_,_⟩ := uniformCubic_coeffs ell A u hA
  unfold corankThreeUniformQ
  gcongr

private def uniformCubicValue {K : Type*} [Field K] (c₀ c₁ c₂ x : K) : K :=
  x^3 + c₂*x^2 + c₁*x + c₀

private theorem uniformCubicValue_ratio {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L c₀ c₁ c₂ x d : K}
    (hL : 0 < L) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hc₀' : L*c₁ ≤ 3*c₀) (hc₁' : L*c₂ ≤ c₁) (hc₂' : 3*L ≤ c₂) :
    uniformCubicValue c₀ c₁ c₂ (x+d) ≤
      uniformCubicValue c₀ c₁ c₂ x * (1+d/(L+x))^3 := by
  let B := L+x
  let q₀ := uniformCubicValue c₀ c₁ c₂ x
  let q₁ := c₁+2*c₂*x+3*x^2
  let q₂ := c₂+3*x
  have hB : 0<B := by dsimp [B]; positivity
  have hBₙ := hB.ne'
  have hq₀ : B*q₁ ≤ 3*q₀ := by
    have h := add_nonneg (add_nonneg (sub_nonneg.mpr hc₀')
      (mul_nonneg (show 0≤2*(c₁-L*c₂) by linarith) hx))
      (mul_nonneg (sub_nonneg.mpr hc₂') (sq_nonneg x))
    have he : 3*q₀-B*q₁ =
        (3*c₀-L*c₁)+2*(c₁-L*c₂)*x+(c₂-3*L)*x^2 := by
      dsimp only [q₀,q₁,B,uniformCubicValue]
      ring
    rw [← he] at h
    exact sub_nonneg.mp h
  have hq₁ : B*q₂ ≤ q₁ := by
    have h := add_nonneg (sub_nonneg.mpr hc₁') (mul_nonneg (sub_nonneg.mpr hc₂') hx)
    have he : q₁-B*q₂ = (c₁-L*c₂)+(c₂-3*L)*x := by dsimp [q₁,q₂,B]; ring
    rw [← he] at h
    exact sub_nonneg.mp h
  have hq₂ : 3*B ≤ q₂ := by dsimp [B,q₂]; linarith
  have hh₁ : q₁ ≤ 3*q₀/B := (le_div_iff₀ hB).mpr (by linarith)
  have hh₂ : q₂ ≤ 3*q₀/B^2 := (le_div_iff₀ (pow_pos hB _)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hq₁ hB.le,hq₀])
  have hh₃ : (1:K) ≤ q₀/B^3 := (le_div_iff₀ (pow_pos hB _)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hq₂ (sq_nonneg B),
      mul_le_mul_of_nonneg_left hq₁ hB.le,hq₀])
  change uniformCubicValue c₀ c₁ c₂ (x+d) ≤ q₀*(1+d/B)^3
  calc
    _ = q₀+q₁*d+q₂*d^2+d^3 := by
      dsimp only [q₀,q₁,q₂,uniformCubicValue]
      ring
    _ ≤ q₀+(3*q₀/B)*d+(3*q₀/B^2)*d^2+(q₀/B^3)*d^3 := by
      simpa using add_le_add (add_le_add
        (add_le_add_right (mul_le_mul_of_nonneg_right hh₁ hd) q₀)
        (mul_le_mul_of_nonneg_right hh₂ (sq_nonneg d)))
        (mul_le_mul_of_nonneg_right hh₃ (pow_nonneg hd 3))
    _ = _ := by field_simp; ring

/-- The shifted cubic ratio bound for the rational formulation. -/
theorem corankThreeUniformQ_ratio (ell A u : ℕ) (hA : 40 ≤ A) {x d : ℚ}
    (hx : 0 ≤ x) (hd : 0 ≤ d) :
    corankThreeUniformQ ell A u (x+d) ≤
      corankThreeUniformQ ell A u x * (1+d/((A:ℚ)+2+x))^3 := by
  obtain ⟨_, _, _, h₀, h₁, h₂⟩ := uniformCubic_coeffs ell A u hA
  exact uniformCubicValue_ratio (by positivity) hx hd h₀ h₁ h₂

/-- The same polynomial on the real deficit variable. -/
def corankThreeUniformRealQ (ell A u : ℕ) (x : ℝ) : ℝ :=
  uniformCubicValue (uniformC₀ ell A u : ℝ) (uniformC₁ ell A u : ℝ)
    (uniformC₂ ell A u : ℝ) x

theorem corankThreeUniformRealQ_pos (ell A u : ℕ) (hA : 40 ≤ A) {x : ℝ} (hx : 0 ≤ x) :
    0 < corankThreeUniformRealQ ell A u x := by
  obtain ⟨h₀, h₁, h₂, _, _, _⟩ := uniformCubic_coeffs ell A u hA
  have h₀' : (0 : ℝ) < (uniformC₀ ell A u : ℝ) := by exact_mod_cast h₀
  have h₁' : (0 : ℝ) < (uniformC₁ ell A u : ℝ) := by exact_mod_cast h₁
  have h₂' : (0 : ℝ) < (uniformC₂ ell A u : ℝ) := by exact_mod_cast h₂
  unfold corankThreeUniformRealQ uniformCubicValue
  positivity

theorem corankThreeUniformRealQ_strictMonoOn (ell A u : ℕ) (hA : 40 ≤ A) :
    StrictMonoOn (corankThreeUniformRealQ ell A u) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  obtain ⟨_, h₁, h₂, _, _, _⟩ := uniformCubic_coeffs ell A u hA
  have h₁' : (0 : ℝ) < (uniformC₁ ell A u : ℝ) := by exact_mod_cast h₁
  have h₂' : (0 : ℝ) < (uniformC₂ ell A u : ℝ) := by exact_mod_cast h₂
  have hlin := mul_lt_mul_of_pos_left hxy h₁'
  have hquad : (uniformC₂ ell A u : ℝ)*x^2 ≤ (uniformC₂ ell A u : ℝ)*y^2 := by gcongr
  have hcub : x^3 ≤ y^3 := by gcongr
  unfold corankThreeUniformRealQ uniformCubicValue
  linarith

theorem corankThreeUniformRealQ_ratio_antitone (ell A u : ℕ) (hA : 40 ≤ A) :
    AntitoneOn (fun x : ℝ => corankThreeUniformRealQ ell A u x / ((A : ℝ)+2+x)^3)
      (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  obtain ⟨_, _, _, h₀, h₁, h₂⟩ := uniformCubic_coeffs ell A u hA
  let L : ℝ := (A : ℝ)+2
  have hL : 0 < L := by dsimp [L]; positivity
  have hh₀ : L * (uniformC₁ ell A u : ℝ) ≤ 3 * (uniformC₀ ell A u : ℝ) := by
    dsimp [L]
    exact_mod_cast h₀
  have hh₁ : L * (uniformC₂ ell A u : ℝ) ≤ (uniformC₁ ell A u : ℝ) := by
    dsimp [L]
    exact_mod_cast h₁
  have hh₂ : 3 * L ≤ (uniformC₂ ell A u : ℝ) := by
    dsimp [L]
    exact_mod_cast h₂
  have hp := uniformCubicValue_ratio hL hx (sub_nonneg.mpr hxy) hh₀ hh₁ hh₂
  change corankThreeUniformRealQ ell A u (x + (y-x)) ≤ _ at hp
  have hxL : 0 < L+x := by positivity
  have hyL : 0 < L+y := by positivity
  rw [add_sub_cancel, show 1+(y-x)/(L+x) = (L+y)/(L+x) by field_simp; ring] at hp
  change corankThreeUniformRealQ ell A u y/(L+y)^3 ≤ corankThreeUniformRealQ ell A u x/(L+x)^3
  apply (div_le_div_iff₀ (pow_pos hyL _) (pow_pos hxL _)).mpr
  rw [div_pow, ← mul_div_assoc] at hp
  exact (le_div_iff₀ (pow_pos hxL _)).mp hp

/-- The common conversion factor between the integral cubic and the
rational sphere-count expression. -/
def corankThreeUniformScale (ell : ℕ) : ℚ := (2:ℚ)^ell/24

theorem corankThreeUniformScale_pos (ell : ℕ) : 0 < corankThreeUniformScale ell := by
  unfold corankThreeUniformScale
  positivity

theorem corankThreeUniformFlat_eq (ell A u z : ℕ) :
    matroidFlatContribution (ell+A+(u+4)) (ell+z) =
      corankThreeUniformScale ell *
        ((2:ℚ)^z*(corankThreeUniformQ ell A u ((A:ℚ)-z)+corankThreeUniformC u)) := by
  unfold matroidFlatContribution corankThreeUniformScale corankThreeUniformQ
    uniformC₀ uniformC₁ uniformC₂ uniformX corankThreeUniformC
  simp only [pow_add, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- The natural choose factor at full mass is precisely the subtracted cubic. -/
theorem corankThreeUniformChoose_eq (ell A u : ℕ) :
    (2:ℚ)^ell * (((ell+A+(u+4)-ell-A-1).choose 3 : ℕ) : ℚ) =
      corankThreeUniformScale ell * corankThreeUniformC u := by
  rw [show ell+A+(u+4)-ell-A-1=u+3 by omega, candidateChooseThreeCast]
  unfold corankThreeUniformScale corankThreeUniformC
  push_cast
  ring

def corankThreeUniformVnorm (ell A u z : ℕ) : ℚ :=
  (2:ℚ)^z * corankThreeUniformQ ell A u ((A:ℚ)-z) -
    corankThreeUniformQ ell A u A

theorem corankThreeUniformV_eq (ell A u z : ℕ) :
    corankThreeUniformV (ell+A+(u+4)) ell A z =
      corankThreeUniformScale ell * corankThreeUniformVnorm ell A u z := by
  unfold corankThreeUniformV matroidPointDifference corankThreeUniformVnorm
  have h0 := corankThreeUniformFlat_eq ell A u 0
  simp only [Nat.cast_zero, sub_zero, pow_zero, one_mul, Nat.add_zero] at h0
  rw [corankThreeUniformFlat_eq, h0]
  rw [corankThreeUniformChoose_eq]
  ring

theorem corankThreeUniformQ_one_le (ell A u : ℕ) (hA : 40 ≤ A) :
    corankThreeUniformQ ell A u 1 ≤ 13/12 * corankThreeUniformQ ell A u 0 := by
  have hAr : (40:ℚ) ≤ A := by exact_mod_cast hA
  have hr : (1:ℚ)/((A:ℚ)+2) ≤ 1/42 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hmain := corankThreeUniformQ_ratio ell A u hA (x:=0) (d:=1) (by norm_num) (by norm_num)
  simp only [zero_add, add_zero] at hmain
  apply hmain.trans
  have hb : (1+(1:ℚ)/((A:ℚ)+2))^3 ≤ 13/12 := calc
    _ ≤ (1+(1:ℚ)/42)^3 := by gcongr
    _ ≤ _ := by norm_num
  rw [mul_comm (13/12)]
  exact mul_le_mul_of_nonneg_left hb (corankThreeUniformQ_pos ell A u hA (by norm_num)).le

theorem corankThreeUniformQ_A_lt (ell A u : ℕ) (hA : 40 ≤ A) :
    corankThreeUniformQ ell A u A < 8 * corankThreeUniformQ ell A u 0 := by
  have hAr : (40:ℚ) ≤ A := by exact_mod_cast hA
  have hr : (A:ℚ)/((A:ℚ)+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hmain := corankThreeUniformQ_ratio ell A u hA (x:=0) (d:=A) (by norm_num) (by positivity)
  simp only [zero_add, add_zero] at hmain
  apply hmain.trans_lt
  have hb : (1+(A:ℚ)/((A:ℚ)+2))^3 < 8 := calc
    _ < (2:ℚ)^3 := by gcongr; linarith
    _ = _ := by norm_num
  rw [mul_comm (8:ℚ)]
  exact mul_lt_mul_of_pos_left hb (corankThreeUniformQ_pos ell A u hA (by norm_num))

private theorem uniformQ_step_lt (ell A u : ℕ) (hA : 40 ≤ A) {x : ℚ} (hx : 0≤x) :
    corankThreeUniformQ ell A u (x+1) < 2 * corankThreeUniformQ ell A u x := by
  have hAr : (40:ℚ)≤A := by exact_mod_cast hA
  have hr : (1:ℚ)/((A:ℚ)+2+x) ≤ 1/42 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hb : (1+(1:ℚ)/((A:ℚ)+2+x))^3 < 2 := calc
    _ ≤ (1+(1:ℚ)/42)^3 := by gcongr
    _ < _ := by norm_num
  apply (corankThreeUniformQ_ratio ell A u hA hx (by norm_num : (0:ℚ)≤1)).trans_lt
  rw [mul_comm (2:ℚ)]
  exact mul_lt_mul_of_pos_left hb (corankThreeUniformQ_pos ell A u hA hx)

private theorem uniformQ_growth_lt (ell A u : ℕ) (hA : 40≤A)
    {x : ℚ} (hx : 0≤x) (k : ℕ) :
    corankThreeUniformQ ell A u (x+(k+1:ℕ)) <
      (2:ℚ)^(k+1) * corankThreeUniformQ ell A u x := by
  induction k with
  | zero => simpa using uniformQ_step_lt ell A u hA hx
  | succ k ih =>
    have hh := uniformQ_step_lt ell A u hA (x:=x+(k+1:ℕ)) (by positivity)
    rw [show x+(k+1+1:ℕ) = (x+(k+1:ℕ))+1 by push_cast; ring, pow_succ]
    exact hh.trans (by nlinarith only [mul_lt_mul_of_pos_left ih (by norm_num : (0:ℚ)<2)])

theorem corankThreeUniformVnorm_pos (ell A u z : ℕ)
    (hA : 40≤A) (hz : 0<z) (hzA : z≤A) :
    0 < corankThreeUniformVnorm ell A u z := by
  unfold corankThreeUniformVnorm
  have hx : (0:ℚ) ≤ (A:ℚ)-z := sub_nonneg.mpr (by exact_mod_cast hzA)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have hh := uniformQ_growth_lt ell A u hA hx k
  rw [show ((A:ℚ) - ((k+1:ℕ):ℚ)) + ((k+1:ℕ):ℚ) = (A:ℚ) by ring] at hh
  exact sub_pos.mpr (by simpa only [Nat.succ_eq_add_one] using hh)

theorem corankThreeUniformVnorm_A_le (ell A u : ℕ) (hA : 40≤A) :
    corankThreeUniformVnorm ell A u A ≤ (2:ℚ)^A*corankThreeUniformQ ell A u 0 := by
  unfold corankThreeUniformVnorm
  rw [sub_self]
  exact sub_le_self _ (corankThreeUniformQ_pos ell A u hA (by positivity)).le

theorem corankThreeUniformVnorm_top (ell A u : ℕ) (hA : 40≤A) :
    ((A-1:ℕ):ℚ)/A*corankThreeUniformVnorm ell A u A -
      corankThreeUniformVnorm ell A u (A-1) ≤
      (2:ℚ)^A*corankThreeUniformQ ell A u 0/2 := by
  let q := corankThreeUniformQ ell A u
  let U := (2:ℚ)^A*q 0
  have hAp : (0:ℚ)<A := by exact_mod_cast (show 0<A by omega)
  have hA' : ((A-1:ℕ):ℚ) = (A:ℚ)-1 := Nat.cast_sub (by omega)
  have hTwo : (2:ℚ)^(A-1)=(2:ℚ)^A/2 := by
    rw [show (2:ℚ)^A=(2:ℚ)^((A-1)+1) by congr 1; omega, pow_succ]
    ring
  have hq : q 0≤q 1 := corankThreeUniformQ_mono ell A u hA (by norm_num) (by norm_num)
  have hAQ : q A ≤ U := by
    have hp : (8:ℚ)≤(2:ℚ)^A := by
      have hh : (2:ℚ)^3 ≤ (2:ℚ)^A := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hh
      exact hh
    exact (corankThreeUniformQ_A_lt ell A u hA).le.trans
      (mul_le_mul_of_nonneg_right hp (corankThreeUniformQ_pos ell A u hA (by norm_num)).le)
  have hV : corankThreeUniformVnorm ell A u (A-1) ≥ U/2-q A := by
    unfold corankThreeUniformVnorm
    rw [hA', show (A:ℚ)-((A:ℚ)-1)=1 by ring,hTwo]
    dsimp only [U,q] at *
    have hh := mul_le_mul_of_nonneg_left hq (show 0≤(2:ℚ)^A/2 by positivity)
    linarith
  have hVA : corankThreeUniformVnorm ell A u A = U-q A := by
    simp [corankThreeUniformVnorm,U,q]
  rw [hVA,hA']
  have hh := div_le_div_of_nonneg_right hAQ hAp.le
  linarith only [hV,hh,show ((A:ℚ)-1)/A*(U-q A) =
    U-q A-U/A+q A/A by field_simp; ring]

theorem corankThreeUniformQ_small_A (ell A u : ℕ) (hA : 40≤A) :
    corankThreeUniformQ ell A u A ≤ (2:ℚ)^A*corankThreeUniformQ ell A u 0/8 := by
  have hp : (64:ℚ)≤(2:ℚ)^A := by
    have hh : (2:ℚ)^6 ≤ (2:ℚ)^A := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hh
    exact hh
  have hm := mul_le_mul_of_nonneg_right hp (corankThreeUniformQ_pos ell A u hA
    (d:=0) (by norm_num)).le
  linarith [corankThreeUniformQ_A_lt ell A u hA]

end
end DaisyRips
