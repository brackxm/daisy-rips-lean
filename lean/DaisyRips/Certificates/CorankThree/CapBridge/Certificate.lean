/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.Uniform.Cubic

namespace DaisyRips
namespace CorankThreeBridgePoly

/-- One rational coefficient with the two monomial exponents. -/
structure Term where
  x : ℕ
  y : ℕ
  c : ℚ
  deriving DecidableEq

abbrev Poly := List Term

def termEval (l u : ℚ) (t : Term) : ℚ := t.c * l^t.x * u^t.y

def eval (l u : ℚ) : Poly → ℚ
  | [] => 0
  | t :: p => termEval l u t + eval l u p

/-- Merge like terms. No external coefficient table or native proof is used. -/
def insert (t : Term) : Poly → Poly
  | [] => [t]
  | s :: p => if t.x = s.x ∧ t.y = s.y then
      ⟨s.x,s.y,t.c+s.c⟩ :: p else s :: insert t p

def add (p q : Poly) : Poly := p.foldr insert q
def scale (c : ℚ) (p : Poly) : Poly := p.map fun t => ⟨t.x,t.y,c*t.c⟩
def shift (t : Term) (p : Poly) : Poly := p.map fun s => ⟨t.x+s.x,t.y+s.y,t.c*s.c⟩
def mul (p q : Poly) : Poly := p.foldr (fun t r => add (shift t q) r) []
def sub (p q : Poly) : Poly := add p (scale (-1) q)
def c (a : ℚ) : Poly := [⟨0,0,a⟩]
def xl : Poly := [⟨1,0,1⟩]
def yu : Poly := [⟨0,1,1⟩]

@[simp] theorem eval_insert (l u : ℚ) (t : Term) (p : Poly) :
    eval l u (insert t p) = termEval l u t + eval l u p := by
  induction p with
  | nil => simp [insert,eval]
  | cons s p ih =>
    unfold insert
    split
    · rename_i h
      rcases h with ⟨hx,hy⟩
      simp only [eval,termEval,hx,hy]
      ring
    · simp only [eval,ih]
      ring

@[simp] theorem eval_add (l u : ℚ) (p q : Poly) :
    eval l u (add p q) = eval l u p + eval l u q := by
  induction p with
  | nil => simp [add,eval]
  | cons t p ih =>
    change eval l u (insert t (add p q)) = _
    rw [eval_insert,ih]
    simp only [eval]
    ring

@[simp] theorem eval_scale (l u a : ℚ) (p : Poly) :
    eval l u (scale a p) = a * eval l u p := by
  induction p with
  | nil => simp [scale,eval]
  | cons t p ih =>
    change termEval l u ⟨t.x,t.y,a*t.c⟩ + eval l u (scale a p) = _
    rw [ih]
    simp only [eval,termEval]
    ring

@[simp] theorem eval_shift (l u : ℚ) (t : Term) (p : Poly) :
    eval l u (shift t p) = termEval l u t * eval l u p := by
  induction p with
  | nil => simp [shift,eval]
  | cons s p ih =>
    change termEval l u ⟨t.x+s.x,t.y+s.y,t.c*s.c⟩ + eval l u (shift t p) = _
    rw [ih]
    simp only [eval,termEval,pow_add]
    ring

@[simp] theorem eval_mul (l u : ℚ) (p q : Poly) :
    eval l u (mul p q) = eval l u p * eval l u q := by
  induction p with
  | nil => simp [mul,eval]
  | cons t p ih =>
    change eval l u (add (shift t q) (mul p q)) = _
    rw [eval_add,eval_shift,ih]
    simp only [eval]
    ring

@[simp] theorem eval_sub (l u : ℚ) (p q : Poly) :
    eval l u (sub p q) = eval l u p - eval l u q := by
  simp [sub,sub_eq_add_neg]

@[simp] theorem eval_c (l u : ℚ) (a : ℚ) : eval l u (c a) = a := by
  simp [c,eval,termEval]
@[simp] theorem eval_xl (l u : ℚ) : eval l u xl = l := by
  simp [xl,eval,termEval]
@[simp] theorem eval_yu (l u : ℚ) : eval l u yu = u := by
  simp [yu,eval,termEval]

def nonnegCoeffs (p : Poly) : Bool := p.all fun t => decide (0 ≤ t.c)
def positiveConstant (p : Poly) : Bool :=
  p.any fun t => decide (t.x = 0 ∧ t.y = 0 ∧ 0 < t.c)

theorem eval_nonneg (l u : ℚ) (hl : 0 ≤ l) (hu : 0 ≤ u) (p : Poly)
    (hp : nonnegCoeffs p = true) : 0 ≤ eval l u p := by
  induction p with
  | nil => exact le_rfl
  | cons s p ih =>
    simp only [nonnegCoeffs,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    change 0 ≤ s.c*l^s.x*u^s.y + eval l u p
    exact add_nonneg (mul_nonneg (mul_nonneg hp.1 (pow_nonneg hl _)) (pow_nonneg hu _)) (ih hp.2)

theorem eval_pos (l u : ℚ) (hl : 0 ≤ l) (hu : 0 ≤ u) (p : Poly)
    (hp : nonnegCoeffs p = true) (hs : positiveConstant p = true) : 0 < eval l u p := by
  induction p with
  | nil => simp [positiveConstant] at hs
  | cons s p ih =>
    simp only [nonnegCoeffs,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    simp only [positiveConstant,List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hs
    change 0 < s.c*l^s.x*u^s.y + eval l u p
    rcases hs with ⟨hx,hy,hc⟩ | hs
    · rw [hx,hy,pow_zero,pow_zero,mul_one,mul_one]
      exact add_pos_of_pos_of_nonneg hc (eval_nonneg l u hl hu p hp.2)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hp.1 (pow_nonneg hl _)) (pow_nonneg hu _)) (ih hp.2 hs)

def massP (A : ℕ) : Poly := add (c A) (add yu (c 4))
def gP : Poly := add yu (c 4)
def CP : Poly := [⟨0,0,24⟩,⟨0,1,44⟩,⟨0,2,24⟩,⟨0,3,4⟩]

/-- The ten coefficients of the cubic flat kernel, with exponents
in the variables ell and u. -/
def qP (A : ℕ) (d : ℚ) : Poly :=
  let x := (A:ℚ)+5+d
  let b := 6*(A:ℚ)+14
  [⟨0,0,x^3-3*x^2+b*x-24⟩, ⟨1,0,3*x^2+b⟩,
   ⟨0,1,6*x^2-6*x+2*b-44⟩, ⟨2,0,3*x+3⟩, ⟨1,1,12*x+6⟩,
   ⟨0,2,12*x-24⟩, ⟨3,0,1⟩, ⟨2,1,6⟩, ⟨1,2,12⟩, ⟨0,3,4⟩]

def vP (A z : ℕ) : Poly :=
  sub (scale ((2:ℚ)^z) (qP A ((A:ℚ)-z))) (qP A A)

def kP (A z : ℕ) : Poly :=
  scale (1/((A:ℚ)-z)) (sub (scale ((z:ℚ)/A) (vP A A)) (vP A z))

/-- The slope on adjacent positive weights, with the denominators cleared. -/
def ratioP (A z : ℕ) : Poly := sub (scale z (kP A (z+1))) (scale (z+1:ℕ) (kP A z))

def w (z : ℕ) : ℚ := (2:ℚ)^z-1

/-- The uniform/free candidate's normalized loss in the loop and girth parameters. -/
def candidateLossP (A : ℕ) : Poly :=
  let g := gP
  let ca := add g (c 2)
  let cb := add g (c 1)
  scale ((2:ℚ)^A)
    (add (sub (scale (1/2) (mul (mul ca cb) (add (qP A 0) (scale (3/4) CP))))
        (scale (1/2) (mul (mul g ca) (add (qP A 1) CP))))
      (scale (1/8) (mul (mul g cb) (add (qP A 2) CP))))

def gapP (A a : ℕ) : Poly :=
  let c₀ := min a (A-a)
  let g := gP
  let M := massP A
  let rem := scale (1/(c₀:ℚ)) (sub M (c a))
  sub (candidateLossP A) (add (add (qP A A) CP)
    (add (mul CP (add (c (w a)) (scale (w c₀) rem)))
      (add (scale (1/(A:ℚ)) (mul M (vP A A)))
        (mul g (add (kP A a) (mul rem (kP A c₀)))))))

/-- Ordered local and global certificates on the finite interval. -/
def check (A : ℕ) : Bool :=
  ((List.range (A-2)).all fun i => nonnegCoeffs (ratioP A (i+1))) &&
    ((List.range (A-1)).all fun i =>
      nonnegCoeffs (gapP A (i+1)) && positiveConstant (gapP A (i+1)))

/-- A successful check certifies the coefficients of each admissible gap polynomial. -/
theorem check_gapP {A a : ℕ} (hcheck : check A = true) (ha : 0 < a) (haA : a < A) :
    nonnegCoeffs (gapP A a) = true ∧ positiveConstant (gapP A a) = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hcheck
  have hcert := hcheck.2 (a - 1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel ha] at hcert

end CorankThreeBridgePoly

/-- Normalized per-class surplus for every weight below the cap. -/
noncomputable def corankThreeBridgeK (ell A u z : ℕ) : ℚ :=
  ((z:ℚ)/A*corankThreeUniformVnorm ell A u A-corankThreeUniformVnorm ell A u z) /
    ((A:ℚ)-z)

/-- Upper loss at a largest class of weight a: each other weight is at
most min(a,A-a) by maximality and the point-pair bound. -/
noncomputable def corankThreeBridgeLoss (ell A u a : ℕ) : ℚ :=
  let C := corankThreeUniformC u
  let g : ℚ := (u:ℚ)+4
  let n : ℚ := (A:ℚ)+g
  let c := min a (A-a)
  let rem := (n-a)/c
  let K := corankThreeBridgeK ell A u
  corankThreeUniformQ ell A u A + C +
    C*(CorankThreeBridgePoly.w a + rem*CorankThreeBridgePoly.w c) +
    n/A*corankThreeUniformVnorm ell A u A +
    g*(K a+rem*K c)

open CorankThreeBridgePoly

theorem corankThreeBridge_eval_q (ell A u : ℕ) (d : ℚ) :
    eval ell u (qP A d) = corankThreeUniformQ ell A u d := by
  simp only [qP,eval,termEval]
  unfold corankThreeUniformQ
  change _ = d^3 + (3*((ell:ℚ)+A+2*(u:ℚ)+5-1))*d^2 +
    (3*((ell:ℚ)+A+2*(u:ℚ)+5)^2-6*(u:ℚ)-16)*d +
    (((ell:ℚ)+A+2*(u:ℚ)+5)^3 + 3*((ell:ℚ)+A+2*(u:ℚ)+5)^2 -
      (6*(u:ℚ)+16)*((ell:ℚ)+A+2*(u:ℚ)+5) - corankThreeUniformC u)
  unfold corankThreeUniformC
  ring

theorem corankThreeBridge_eval_C (ell u : ℕ) :
    eval ell u CP = corankThreeUniformC u := by
  simp only [CP, eval, termEval, corankThreeUniformC]
  ring

theorem corankThreeBridge_eval_candidateLoss (ell A u : ℕ) :
    eval ell u (candidateLossP A) =
      corankThreeUniformCandidateLoss A (u + 4) (corankThreeUniformC u)
        (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1)
        (corankThreeUniformQ ell A u 2) := by
  simp only [candidateLossP, gP, eval_scale, eval_add, eval_sub, eval_mul, eval_c, eval_yu,
    corankThreeBridge_eval_C, corankThreeBridge_eval_q, corankThreeUniformCandidateLoss,
    Nat.cast_add, Nat.cast_ofNat]
  ring

theorem corankThreeBridge_eval_v (ell A u z : ℕ) :
    eval ell u (vP A z) = corankThreeUniformVnorm ell A u z := by
  simp [vP,corankThreeBridge_eval_q,corankThreeUniformVnorm]

theorem corankThreeBridge_eval_k (ell A u z : ℕ) :
    eval ell u (kP A z) = corankThreeBridgeK ell A u z := by
  simp only [kP,eval_scale,eval_sub,corankThreeBridge_eval_v,corankThreeBridgeK]
  ring

theorem corankThreeBridge_eval_gap (ell A u a : ℕ) :
    eval ell u (gapP A a) =
      corankThreeUniformCandidateLoss A (u+4) (corankThreeUniformC u)
        (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1)
        (corankThreeUniformQ ell A u 2) - corankThreeBridgeLoss ell A u a := by
  simp only [gapP, corankThreeBridgeLoss, massP, gP, eval_sub, eval_add, eval_scale,
    eval_mul, eval_c, eval_yu, corankThreeBridge_eval_C, corankThreeBridge_eval_q,
    corankThreeBridge_eval_v, corankThreeBridge_eval_k, corankThreeBridge_eval_candidateLoss]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every finite cap certificate is reduced in the kernel. Each cap is
checked separately to bound the size of the kernel reduction. -/
theorem corankThreeBridge_check (A : ℕ) (h₁ : 8 ≤ A) (h₂ : A < 40) :
    CorankThreeBridgePoly.check A = true := by
  interval_cases A <;> decide +kernel

private theorem corankThreeBridgeK_ratio_step_of_check (ell A u z : ℕ)
    (hc : CorankThreeBridgePoly.check A = true) (hz : 0 < z) (hzA : z+1 < A) :
    corankThreeBridgeK ell A u z / z ≤ corankThreeBridgeK ell A u (z+1) / (z+1:ℕ) := by
  simp only [CorankThreeBridgePoly.check,Bool.and_eq_true,List.all_eq_true] at hc
  have hi : z-1 ∈ List.range (A-2) := List.mem_range.mpr (by omega)
  have hcert := hc.1 (z-1) hi
  rw [Nat.sub_add_cancel (by omega : 1≤z)] at hcert
  have he := eval_nonneg (ell:ℚ) u (by positivity) (by positivity) _ hcert
  simp only [ratioP,eval_sub,eval_scale,corankThreeBridge_eval_k] at he
  apply (div_le_div_iff₀ (by exact_mod_cast hz) (by positivity)).2
  linarith only [he]

theorem corankThreeBridgeK_ratio_step (ell A u z : ℕ)
    (h₁ : 8 ≤ A) (h₂ : A < 40) (hz : 0 < z) (hzA : z+1 < A) :
    corankThreeBridgeK ell A u z / z ≤ corankThreeBridgeK ell A u (z+1) / (z+1:ℕ) :=
  corankThreeBridgeK_ratio_step_of_check ell A u z (corankThreeBridge_check A h₁ h₂) hz hzA

/-- A successful check makes the surplus per unit monotone on the admissible weights. -/
theorem corankThreeBridgeK_ratio_of_check (ell A u z b : ℕ)
    (hc : CorankThreeBridgePoly.check A = true) (hz : 0 < z) (hzb : z ≤ b) (hb : b < A) :
    corankThreeBridgeK ell A u z / z ≤ corankThreeBridgeK ell A u b / b := by
  have hmono : MonotoneOn (fun i : ℕ => corankThreeBridgeK ell A u i / i) (Set.Ico 1 A) :=
    monotoneOn_of_le_succ Set.ordConnected_Ico fun i _ hi hi' =>
      corankThreeBridgeK_ratio_step_of_check ell A u i hc hi.1 hi'.2
  exact hmono ⟨hz, hzb.trans_lt hb⟩ ⟨hz.trans_le hzb, hb⟩ hzb

theorem corankThreeBridgeK_ratio (ell A u z b : ℕ)
    (h₁ : 8≤A) (h₂ : A<40) (hz : 0<z) (hzb : z≤b) (hb : b<A) :
    corankThreeBridgeK ell A u z/z ≤ corankThreeBridgeK ell A u b/b :=
  corankThreeBridgeK_ratio_of_check ell A u z b (corankThreeBridge_check A h₁ h₂) hz hzb hb

theorem corankThreeBridgeLoss_lt_candidate (ell A u a : ℕ)
    (h₁ : 8≤A) (h₂ : A<40) (ha : 0<a) (haA : a<A) :
    corankThreeBridgeLoss ell A u a <
      corankThreeUniformCandidateLoss A (u+4) (corankThreeUniformC u)
        (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1)
        (corankThreeUniformQ ell A u 2) := by
  obtain ⟨hN,hP⟩ := check_gapP (corankThreeBridge_check A h₁ h₂) ha haA
  have he := eval_pos (ell:ℚ) u (by positivity) (by positivity) _ hN hP
  rw [corankThreeBridge_eval_gap] at he
  exact sub_pos.mp he

end DaisyRips
