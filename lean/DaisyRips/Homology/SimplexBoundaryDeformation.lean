/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationFaceUnion
import Mathlib.Topology.Order.Lattice

open Convexity Set
open scoped ContinuousMap

namespace DaisyRips

noncomputable section

private abbrev CoordSimplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private def simplexMinimumWeight {n : ℕ} (x : CoordSimplex n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x.weights

private theorem simplexMinimumWeight_nonneg {n : ℕ} (x : CoordSimplex n) :
    0 ≤ simplexMinimumWeight x :=
  Finset.le_inf' _ _ (fun i _ => x.weights_nonneg i)

private theorem simplexMinimumWeight_le {n : ℕ} (x : CoordSimplex n) (i : Fin (n + 1)) :
    simplexMinimumWeight x ≤ x.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem continuous_simplexMinimumWeight (n : ℕ) :
    Continuous (simplexMinimumWeight (n := n)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => StdSimplex.continuous_weights_apply ℝ i)

/-- The open barycentric collar consists of points with a coordinate less than `ε`. -/
def simplexCoordinateBoundaryCollar (n : ℕ) (ε : ℝ) : Set (CoordSimplex n) :=
  {x | simplexMinimumWeight x < ε}

theorem simplexCoordinateBoundaryCollar_isOpen (n : ℕ) (ε : ℝ) :
    IsOpen (simplexCoordinateBoundaryCollar n ε) :=
  isOpen_lt (continuous_simplexMinimumWeight n) continuous_const

theorem simplexCoordinateBoundary_subset_collar (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    simplexCoordinateBoundary n ⊆ simplexCoordinateBoundaryCollar n ε := by
  rintro x ⟨i, hi⟩
  exact (hi ▸ simplexMinimumWeight_le x i).trans_lt hε

private theorem simplexMinimumWeight_eq_zero_iff (n : ℕ) (x : CoordSimplex n) :
    simplexMinimumWeight x = 0 ↔ x ∈ simplexCoordinateBoundary n := by
  constructor
  · intro hm
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.weights
    exact ⟨i, hi.symm.trans hm⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ simplexMinimumWeight_le x i) (simplexMinimumWeight_nonneg x)

/-- The boundary of the coordinate simplex is closed, including in dimension zero. -/
theorem simplexCoordinateBoundary_isClosed (n : ℕ) : IsClosed (simplexCoordinateBoundary n) := by
  have h : simplexCoordinateBoundary n = {x | simplexMinimumWeight x = 0} := by
    ext x
    exact (simplexMinimumWeight_eq_zero_iff n x).symm
  rw [h]
  exact isClosed_eq (continuous_simplexMinimumWeight n) continuous_const

private def simplexWeightReduction {n : ℕ} (ε : ℝ) (p : unitInterval × CoordSimplex n) : ℝ :=
  (p.1 : ℝ) * min (simplexMinimumWeight p.2) ε

private theorem simplexWeightReduction_nonneg {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (p : unitInterval × CoordSimplex n) : 0 ≤ simplexWeightReduction ε p :=
  mul_nonneg p.1.prop.1 (le_min (simplexMinimumWeight_nonneg p.2) hε)

private theorem simplexWeightReduction_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (p : unitInterval × CoordSimplex n) :
    simplexWeightReduction ε p ≤ min (simplexMinimumWeight p.2) ε :=
  calc
    _ ≤ 1 * min (simplexMinimumWeight p.2) ε :=
      mul_le_mul_of_nonneg_right p.1.prop.2 (le_min (simplexMinimumWeight_nonneg p.2) hε)
    _ = _ := one_mul _

private theorem simplexWeightedMinimum_le_one {n : ℕ} (x : CoordSimplex n) :
    ((n + 1 : ℕ) : ℝ) * simplexMinimumWeight x ≤ 1 := by
  calc
    _ = ∑ _ : Fin (n + 1), simplexMinimumWeight x := by simp [nsmul_eq_mul]
    _ ≤ ∑ i, x.weights i := Finset.sum_le_sum (fun i _ => simplexMinimumWeight_le x i)
    _ = 1 := x.total_of_fintype

private theorem simplexDeformationScale_pos {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (p : unitInterval × CoordSimplex n) :
    0 < 1 - ((n + 1 : ℕ) : ℝ) * simplexWeightReduction ε p := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  apply sub_pos.mpr
  rw [mul_comm]
  exact (lt_div_iff₀ hn).mp (((simplexWeightReduction_le hε p).trans (min_le_right _ _)).trans_lt hε')

private def simplexDeformationPoint {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (p : unitInterval × CoordSimplex n) :
    CoordSimplex n := by
  let r := simplexWeightReduction ε p
  let w : Fin (n + 1) → ℝ := fun i => (p.2.weights i - r) / (1 - ((n + 1 : ℕ) : ℝ) * r)
  have hden := simplexDeformationScale_pos hε hε' p
  refine ⟨Finsupp.equivFunOnFinite.symm w, fun i => ?_, ?_⟩
  · have hr := ((simplexWeightReduction_le hε p).trans (min_le_left _ _)).trans
      (simplexMinimumWeight_le p.2 i)
    exact div_nonneg (sub_nonneg.mpr hr) hden.le
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, w i) = 1
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, p.2.total_of_fintype,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact mul_inv_cancel₀ hden.ne'

/-- A deformation of the entire simplex, stationary on its boundary.
It subtracts the smaller of `ε` and the minimum barycentric weight, then
renormalizes. Its final map retracts the open `ε` collar to the boundary. -/
def simplexCoordinateBoundaryDeformation (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) : C(unitInterval × CoordSimplex n, CoordSimplex n) where
  toFun := simplexDeformationPoint hε hε'
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous (fun p : unitInterval × CoordSimplex n =>
      (p.2.weights i - simplexWeightReduction ε p) /
        (1 - ((n + 1 : ℕ) : ℝ) * simplexWeightReduction ε p))
    have hr : Continuous (simplexWeightReduction (n := n) ε) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (((continuous_simplexMinimumWeight n).comp continuous_snd).min continuous_const)
    exact (((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd).sub hr).div
      (continuous_const.sub (continuous_const.mul hr))
      (fun p => (simplexDeformationScale_pos hε hε' p).ne')

private theorem simplexCoordinateBoundaryDeformation_weights (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (p : unitInterval × CoordSimplex n) (i : Fin (n + 1)) :
    (simplexCoordinateBoundaryDeformation n hε hε' p).weights i =
      (p.2.weights i - simplexWeightReduction ε p) /
        (1 - ((n + 1 : ℕ) : ℝ) * simplexWeightReduction ε p) := rfl

@[simp]
theorem simplexCoordinateBoundaryDeformation_zero (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (x : CoordSimplex n) :
    simplexCoordinateBoundaryDeformation n hε hε' (0, x) = x := by
  ext i
  simp [simplexCoordinateBoundaryDeformation_weights, simplexWeightReduction]

theorem simplexCoordinateBoundaryDeformation_fixed (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (t : unitInterval) (x : simplexCoordinateBoundary n) :
    simplexCoordinateBoundaryDeformation n hε hε' (t, x.val) = x.val := by
  have hm := (simplexMinimumWeight_eq_zero_iff n x.val).mpr x.prop
  ext i
  simp [simplexCoordinateBoundaryDeformation_weights, simplexWeightReduction, hm, min_eq_left hε]

theorem simplexCoordinateBoundaryDeformation_mem_collar (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (t : unitInterval) (x : simplexCoordinateBoundaryCollar n ε) :
    simplexCoordinateBoundaryDeformation n hε hε' (t, x.val) ∈ simplexCoordinateBoundaryCollar n ε := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.val.weights
  let r := simplexWeightReduction ε (t, x.val)
  have hden := simplexDeformationScale_pos hε hε' (t, x.val)
  have hr : 0 ≤ r := simplexWeightReduction_nonneg hε (t, x.val)
  have hscaled := mul_le_mul_of_nonneg_right (simplexWeightedMinimum_le_one x.val) hr
  change simplexMinimumWeight (simplexCoordinateBoundaryDeformation n hε hε' (t, x.val)) < ε
  apply (simplexMinimumWeight_le _ i).trans_lt
  refine lt_of_le_of_lt ?_ x.prop
  rw [simplexCoordinateBoundaryDeformation_weights, ← show simplexMinimumWeight x.val = x.val.weights i from hi]
  apply (div_le_iff₀ hden).mpr
  change simplexMinimumWeight x.val - r ≤ simplexMinimumWeight x.val * (1 - ((n + 1 : ℕ) : ℝ) * r)
  nlinarith only [hscaled]

theorem simplexCoordinateBoundaryDeformation_one (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε < 1 / ((n + 1 : ℕ) : ℝ)) (x : simplexCoordinateBoundaryCollar n ε) :
    simplexCoordinateBoundaryDeformation n hε hε' (1, x.val) ∈ simplexCoordinateBoundary n := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.val.weights
  refine ⟨i, ?_⟩
  have hx : simplexMinimumWeight x.val ≤ ε := (show simplexMinimumWeight x.val < ε from x.prop).le
  rw [simplexCoordinateBoundaryDeformation_weights, simplexWeightReduction, min_eq_left hx,
    show simplexMinimumWeight x.val = x.val.weights i from hi]
  simp

end
end DaisyRips
