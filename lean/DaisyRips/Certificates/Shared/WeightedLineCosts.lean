/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.WeightedLineReplacement

open Finset
open scoped Classical

namespace DaisyRips
noncomputable section

def weightedLineDelta111 (n ell : ℕ) : ℚ :=
  -matroidFlatContribution n (ell+3) + 3*matroidFlatContribution n (ell+2) -
    3*matroidFlatContribution n (ell+1) + matroidFlatContribution n ell +
    (2:ℚ)^ell * (4*((n-ell-4).choose 3:ℚ) - 3*((n-ell-3).choose 3:ℚ))

def weightedLineDelta211 (n ell : ℕ) : ℚ :=
  -matroidFlatContribution n (ell+4) + 2*matroidFlatContribution n (ell+3) -
    2*matroidFlatContribution n (ell+1) + matroidFlatContribution n ell +
    (2:ℚ)^ell * (10*((n-ell-5).choose 3:ℚ) -
      6*((n-ell-4).choose 3:ℚ) - ((n-ell-3).choose 3:ℚ))

def weightedLineDelta1111 (n ell : ℕ) : ℚ :=
  -matroidFlatContribution n (ell+4) + 6*matroidFlatContribution n (ell+2) -
    8*matroidFlatContribution n (ell+1) + 3*matroidFlatContribution n ell +
    (2:ℚ)^ell * (11*((n-ell-5).choose 3:ℚ) - 6*((n-ell-3).choose 3:ℚ))

private theorem pair_eq_pair {ι : Type*} [DecidableEq ι] (a b c d : ι) :
    ({a,b} : Finset ι) = {c,d} ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h
    have ha : a=c ∨ a=d := by
      have ht : a ∈ ({c,d} : Finset ι) := by rw [← h]; simp
      simpa using ht
    have hb : b=c ∨ b=d := by
      have ht : b ∈ ({c,d} : Finset ι) := by rw [← h]; simp
      simpa using ht
    have hc : c=a ∨ c=b := by
      have ht : c ∈ ({a,b} : Finset ι) := by rw [h]; simp
      simpa using ht
    have hd : d=a ∨ d=b := by
      have ht : d ∈ ({a,b} : Finset ι) := by rw [h]; simp
      simpa using ht
    aesop
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

private theorem powerset_singleton {ι : Type*} [DecidableEq ι] (x : ι) :
    ({x} : Finset ι).powerset = {∅, {x}} := by
  change (insert x (∅ : Finset ι)).powerset = _
  rw [Finset.powerset_insert, Finset.powerset_empty]
  simp

theorem matroidWeightedLineDelta_pair {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ) (hU : U.card = 2) :
    matroidWeightedLineDelta n ell U a = 0 := by
  have h : U.powersetCard 2 = {U} := by rw [← hU, Finset.powersetCard_self]
  simp [matroidWeightedLineDelta, h]

theorem matroidWeightedLineDelta_111 {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (x y z : ι) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : ι → ℕ) (hx : a x = 1) (hy : a y = 1) (hz : a z = 1) :
    matroidWeightedLineDelta n ell {x,y,z} a = weightedLineDelta111 n ell := by
  simp [matroidWeightedLineDelta, matroidWeightedLineValue, matroidPointDifference,
    Finset.powersetCard_eq_filter, Finset.powerset_insert, powerset_singleton, Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert, Finset.card_insert_of_notMem, pair_eq_pair, hxy, hxz, hyz,
    Ne.symm hxy, Ne.symm hyz, hx, hy, hz, weightedLineDelta111, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  ring

theorem matroidWeightedLineDelta_211 {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (x y z : ι) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : ι → ℕ) (hx : a x = 2) (hy : a y = 1) (hz : a z = 1) :
    matroidWeightedLineDelta n ell {x,y,z} a = weightedLineDelta211 n ell := by
  simp [matroidWeightedLineDelta, matroidWeightedLineValue, matroidPointDifference,
    Finset.powersetCard_eq_filter, Finset.powerset_insert, powerset_singleton, Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert, Finset.card_insert_of_notMem, pair_eq_pair, hxy, hxz, hyz,
    Ne.symm hxy, Ne.symm hyz, hx, hy, hz, weightedLineDelta211, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  ring

theorem matroidWeightedLineDelta_1111 {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (w x y z : ι) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : ι → ℕ) (hw : a w = 1) (hx : a x = 1) (hy : a y = 1) (hz : a z = 1) :
    matroidWeightedLineDelta n ell {w,x,y,z} a = weightedLineDelta1111 n ell := by
  simp [matroidWeightedLineDelta, matroidWeightedLineValue, matroidPointDifference,
    Finset.powersetCard_eq_filter, Finset.powerset_insert, powerset_singleton, Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert, Finset.card_insert_of_notMem, pair_eq_pair, hxy, hxz, hyz, hwx, hwy, hwz,
    Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, Ne.symm hwx, Ne.symm hwy,
    hw, hx, hy, hz, weightedLineDelta1111, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  ring

private theorem choose_three_cast (k : ℕ) :
    (k.choose 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  have hd : (k.descFactorial 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    cases k with
    | zero => norm_num [Nat.descFactorial]
    | succ k =>
      cases k with
      | zero => norm_num [Nat.descFactorial]
      | succ k =>
        simp only [Nat.descFactorial, Nat.add_sub_cancel, Nat.sub_zero, mul_one,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSubDiff]
        ring
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
  norm_num only [Nat.cast_mul, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat] at h
  rw [hd] at h
  linarith

def weightedLineC4 (ell u : ℕ) : ℚ :=
  5*(ell:ℚ)^3 + 30*ell^2*u + 114*ell^2 + 60*ell*u^2 + 426*ell*u + 757*ell +
    20*u^3 + 420*u^2 + 1960*u + 2640

def weightedLineP4 (ell u : ℕ) : ℚ :=
  (ell:ℚ)^3 + 6*ell^2*u + 22*ell^2 + 12*ell*u^2 + 82*ell*u + 141*ell +
    4*u^3 + 84*u^2 + 360*u + 432

def weightedLineQ4 (ell u : ℕ) : ℚ :=
  13*(ell:ℚ)^3 + 78*ell^2*u + 282*ell^2 + 156*ell*u^2 + 1050*ell*u + 1781*ell +
    52*u^3 + 1092*u^2 + 4664*u + 5568

theorem weightedLineC4_pos (ell u : ℕ) : 0 < weightedLineC4 ell u := by
  unfold weightedLineC4
  positivity

theorem weightedLineP4_pos (ell u : ℕ) : 0 < weightedLineP4 ell u := by
  unfold weightedLineP4
  positivity

theorem weightedLineQ4_pos (ell u : ℕ) : 0 < weightedLineQ4 ell u := by
  unfold weightedLineQ4
  positivity

theorem weightedLineDelta1111_certificate (ell u : ℕ) :
    -24 * weightedLineDelta1111 (ell+u+8) ell = (2:ℚ)^ell * weightedLineC4 ell u := by
  have h3 : ell+u+8-ell-3 = u+5 := by omega
  have h5 : ell+u+8-ell-5 = u+3 := by omega
  simp only [weightedLineDelta1111, h3, h5, choose_three_cast,
    matroidFlatContribution, weightedLineC4, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

theorem weightedLineDelta111_density_certificate (ell u : ℕ) :
    24 * (2*weightedLineDelta111 (ell+u+8) ell - weightedLineDelta1111 (ell+u+8) ell) =
      3*(2:ℚ)^ell * weightedLineP4 ell u := by
  have h3 : ell+u+8-ell-3 = u+5 := by omega
  have h4 : ell+u+8-ell-4 = u+4 := by omega
  have h5 : ell+u+8-ell-5 = u+3 := by omega
  simp only [weightedLineDelta111, weightedLineDelta1111, h3, h4, h5, choose_three_cast,
    matroidFlatContribution, weightedLineP4, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

theorem weightedLineDelta211_density_certificate (ell u : ℕ) :
    24 * (weightedLineDelta1111 (ell+u+8) ell - 6*weightedLineDelta211 (ell+u+8) ell) =
      (2:ℚ)^ell * weightedLineQ4 ell u := by
  have h3 : ell+u+8-ell-3 = u+5 := by omega
  have h4 : ell+u+8-ell-4 = u+4 := by omega
  have h5 : ell+u+8-ell-5 = u+3 := by omega
  simp only [weightedLineDelta211, weightedLineDelta1111, h3, h4, h5, choose_three_cast,
    matroidFlatContribution, weightedLineQ4, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

theorem weightedLineDelta111_neg (ell u : ℕ) : weightedLineDelta111 (ell+u+8) ell < 0 := by
  have hC := weightedLineDelta1111_certificate ell u
  have hP := weightedLineDelta111_density_certificate ell u
  have hp : 0 < weightedLineC4 ell u - 3*weightedLineP4 ell u := by
    unfold weightedLineC4 weightedLineP4
    ring_nf
    positivity
  have hpow : 0 < (2:ℚ)^ell * (weightedLineC4 ell u - 3*weightedLineP4 ell u) :=
    mul_pos (by positivity) hp
  nlinarith

/-- Cost signs and both density comparisons follow from literal positive
polynomial identities at every ell>=0 and m>=8. -/
theorem weightedLineCapFour_cost_comparisons (n ell : ℕ) (hm : ell+8 ≤ n) :
    weightedLineDelta1111 n ell < 0 ∧
    weightedLineDelta1111 n ell < 2*weightedLineDelta111 n ell ∧
    6*weightedLineDelta211 n ell < weightedLineDelta1111 n ell := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hm
  have hn : n = ell+u+8 := by omega
  rw [hn]
  have hC := weightedLineDelta1111_certificate ell u
  have hP := weightedLineDelta111_density_certificate ell u
  have hQ := weightedLineDelta211_density_certificate ell u
  have hpC : 0 < (2:ℚ)^ell * weightedLineC4 ell u := mul_pos (by positivity) (weightedLineC4_pos ell u)
  have hpP : 0 < 3*(2:ℚ)^ell * weightedLineP4 ell u := mul_pos (by positivity) (weightedLineP4_pos ell u)
  have hpQ : 0 < (2:ℚ)^ell * weightedLineQ4 ell u := mul_pos (by positivity) (weightedLineQ4_pos ell u)
  exact ⟨by linarith, by linarith, by linarith⟩

end
end DaisyRips
