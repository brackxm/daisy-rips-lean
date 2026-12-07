/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.CapBridge.Certificate

/-! Sparse polynomials for the affine count substitutions in the dual-line
certificate. Exponents are indexed by the coordinate of the free parameter. -/

namespace DaisyRips.CorankThreeSparseGap

abbrev Exponents := List ℕ

namespace Exponents

/-- Add exponent lists, with missing coordinates treated as zero. -/
def add : Exponents → Exponents → Exponents
  | [], right => right
  | left, [] => left
  | a :: as, b :: bs => (a + b) :: add as bs

def zero : Exponents := []

def powerAt (i degree : ℕ) : Exponents :=
  if degree = 0 then [] else List.replicate i 0 ++ [degree]

def var (i : ℕ) : Exponents := powerAt i 1

def value : Exponents → (ℕ → ℚ) → ℚ
  | [], _ => 1
  | e :: es, x => x 0 ^ e * value es (fun i => x (i + 1))

theorem value_add (a b : Exponents) (x : ℕ → ℚ) :
    (add a b).value x = a.value x * b.value x := by
  induction a generalizing b x with
  | nil => simp [add, value]
  | cons a as ih =>
    cases b with
    | nil => simp [add, value]
    | cons b bs =>
      simp only [add, value, pow_add, ih]
      ring

@[simp] theorem value_powerAt (x : ℕ → ℚ) (i degree : ℕ) :
    (powerAt i degree).value x = x i ^ degree := by
  by_cases hd : degree = 0
  · simp [powerAt, hd, value]
  induction i generalizing x with
  | zero => simp [powerAt, hd, value]
  | succ i ih =>
    simpa [powerAt, hd, List.replicate_succ, value, Nat.add_comm] using ih (fun i => x (i + 1))

@[simp] theorem value_var (x : ℕ → ℚ) (i : ℕ) : (var i).value x = x i := by
  simp [var]

theorem value_nonneg (e : Exponents) (x : ℕ → ℚ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  induction e generalizing x with
  | nil => simp [value]
  | cons j e ih =>
    exact mul_nonneg (pow_nonneg (hx 0) _) (ih _ (fun i => hx (i + 1)))

end Exponents

structure Term where
  exps : Exponents
  coeff : ℚ

abbrev Poly := List Term

def evalTerm (x : ℕ → ℚ) (t : Term) : ℚ := t.coeff * t.exps.value x

def eval (x : ℕ → ℚ) : Poly → ℚ
  | [] => 0
  | t :: ts => evalTerm x t + eval x ts

private def mergeHead (t : Term) (p : Poly) (mergeRest : Poly → Poly) : Poly → Poly
  | [] => t :: p
  | s :: q =>
    if t.exps = s.exps then
      if t.coeff + s.coeff = 0 then mergeRest q
      else ⟨s.exps, t.coeff + s.coeff⟩ :: mergeRest q
    else if t.exps.lex s.exps then t :: mergeRest (s :: q)
    else s :: mergeHead t p mergeRest q

def add : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => mergeHead t p (add p) q

def scale (a : ℚ) (p : Poly) : Poly := p.map fun t => ⟨t.exps, a * t.coeff⟩

def sub (p q : Poly) : Poly := add p (scale (-1) q)

def shift (a : Term) (p : Poly) : Poly := p.map fun t => ⟨a.exps.add t.exps, a.coeff * t.coeff⟩

def mul (p q : Poly) : Poly := p.foldr (fun t r => add (shift t q) r) []

def scalar (a : ℚ) : Poly := if a = 0 then [] else [⟨Exponents.zero, a⟩]

def var (i : ℕ) : Poly := [⟨Exponents.var i, 1⟩]

def pow (p : Poly) : ℕ → Poly
  | 0 => scalar 1
  | n + 1 => mul (pow p n) p

def sum {α : Type*} (p : α → Poly) (xs : List α) : Poly := (xs.map p).foldr add []

private theorem eval_mergeHead (x : ℕ → ℚ) (t : Term) (p : Poly) (mergeRest : Poly → Poly)
    (ih : ∀ q, eval x (mergeRest q) = eval x p + eval x q) (q : Poly) :
    eval x (mergeHead t p mergeRest q) = evalTerm x t + eval x p + eval x q := by
  induction q with
  | nil => simp [mergeHead, eval]
  | cons s q hq =>
    unfold mergeHead
    split
    · rename_i h
      split
      · rename_i hz
        rw [ih]
        simp only [eval, evalTerm, h]
        linear_combination -(s.exps.value x) * hz
      · simp only [eval, evalTerm, h, ih]
        ring
    · split
      · simp only [eval, ih]
        ring
      · simp only [eval, hq]
        ring

@[simp] theorem eval_add (x : ℕ → ℚ) (p q : Poly) :
    eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons t p ih =>
    exact eval_mergeHead x t p (add p) ih q

theorem eval_eq_sum (x : ℕ → ℚ) (p : Poly) :
    eval x p = (p.map (evalTerm x)).sum := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [eval, List.map_cons, List.sum_cons, ih]

private theorem eval_map_eq_mul (x : ℕ → ℚ) (p : Poly) (f : Term → Term) (a : ℚ)
    (h : ∀ t, evalTerm x (f t) = a * evalTerm x t) :
    eval x (p.map f) = a * eval x p := by
  simp only [eval_eq_sum, List.map_map, Function.comp_def, h, List.sum_map_mul_left]

@[simp] theorem eval_scale (x : ℕ → ℚ) (a : ℚ) (p : Poly) :
    eval x (scale a p) = a * eval x p := by
  apply eval_map_eq_mul
  intro t
  exact mul_assoc a t.coeff (t.exps.value x)

@[simp] theorem eval_sub (x : ℕ → ℚ) (p q : Poly) :
    eval x (sub p q) = eval x p - eval x q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_shift (x : ℕ → ℚ) (t : Term) (p : Poly) :
    eval x (shift t p) = evalTerm x t * eval x p := by
  apply eval_map_eq_mul
  intro s
  simpa only [evalTerm, Exponents.value_add] using
    (mul_mul_mul_comm t.coeff s.coeff (t.exps.value x) (s.exps.value x))

@[simp] theorem eval_mul (x : ℕ → ℚ) (p q : Poly) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul, eval]
  | cons t p ih =>
    change eval x (add (shift t q) (mul p q)) = _
    rw [eval_add, eval_shift, ih, eval, add_mul]

@[simp] theorem eval_scalar (x : ℕ → ℚ) (a : ℚ) : eval x (scalar a) = a := by
  unfold scalar
  split_ifs with h
  · simp [eval, h]
  · simp [eval, evalTerm, Exponents.zero, Exponents.value]

@[simp] theorem eval_var (x : ℕ → ℚ) (i : ℕ) : eval x (var i) = x i := by
  simp [var, eval, evalTerm]

@[simp] theorem eval_pow (x : ℕ → ℚ) (p : Poly) (n : ℕ) :
    eval x (pow p n) = eval x p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow, eval_mul, ih, pow_succ]

@[simp] theorem eval_sum {α : Type*} (x : ℕ → ℚ) (p : α → Poly) (xs : List α) :
    eval x (sum p xs) = (xs.map fun i => eval x (p i)).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change eval x (add (p i) (sum p xs)) = _
    rw [eval_add, ih]
    rfl

/-- Substitute the affine girth polynomial into a two-variable expression.
The loop variable occupies coordinate zero. -/
def substitute (u : Poly) (p : CorankThreeBridgePoly.Poly) : Poly :=
  sum (fun t => scale t.c (mul ([⟨Exponents.powerAt 0 t.x, 1⟩] : Poly) (pow u t.y))) p

@[simp] theorem eval_substitute (x : ℕ → ℚ) (u : Poly) (p : CorankThreeBridgePoly.Poly) :
    eval x (substitute u p) = CorankThreeBridgePoly.eval (x 0) (eval x u) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change eval x (add
      (scale t.c (mul [⟨Exponents.powerAt 0 t.x, 1⟩] (pow u t.y))) (substitute u p)) = _
    simp [ih, eval, evalTerm, CorankThreeBridgePoly.eval,
      CorankThreeBridgePoly.termEval, mul_assoc]

def chooseTwo (p : Poly) : Poly := scale (1 / 2) (mul p (sub p (scalar 1)))

@[simp] theorem eval_chooseTwo (x : ℕ → ℚ) (p : Poly) :
    eval x (chooseTwo p) = eval x p * (eval x p - 1) / 2 := by
  simp [chooseTwo]
  ring

/-- Omit zero coefficients left by exact cancellation. -/
def support (p : Poly) : Poly := p.filter fun t => t.coeff != 0

def constant (p : Poly) : ℚ :=
  ((p.filter fun t => decide (t.exps = Exponents.zero)).map Term.coeff).sum

private theorem term_nonneg (x : ℕ → ℚ) (hx : ∀ i, 0 ≤ x i) (t : Term)
    (ht : 0 ≤ t.coeff) : 0 ≤ evalTerm x t := by
  exact mul_nonneg ht (Exponents.value_nonneg _ x hx)

theorem eval_ge_constant (x : ℕ → ℚ) (hx : ∀ i, 0 ≤ x i) (p : Poly)
    (hp : ∀ t ∈ p, 0 ≤ t.coeff) : constant p ≤ eval x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht := hp t (by simp)
    have htail := ih (fun s hs => hp s (by simp [hs]))
    by_cases h : t.exps = Exponents.zero
    · have hterm : evalTerm x t = t.coeff := by
        simp [evalTerm, h, Exponents.zero, Exponents.value]
      simp only [constant, List.filter_cons, decide_eq_true h,
        ite_eq_left, List.map_cons, List.sum_cons] at htail ⊢

      simpa only [eval, hterm, add_comm t.coeff] using (add_le_add_left htail t.coeff)
    · simpa [constant, eval, h] using htail.trans (le_add_of_nonneg_left (term_nonneg x hx t ht))

end DaisyRips.CorankThreeSparseGap
