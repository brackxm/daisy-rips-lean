/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereBouquets
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped RealInnerProductSpace

namespace DaisyRips

/-- The closed unit ball of dimension `d`, including a point in degree zero. -/
noncomputable abbrev EuclideanClosedBall (d : ℕ) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

private noncomputable def hemisphereProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (hp : ‖p‖ = 1) (u : E) :
    (ℝ ∙ p)ᗮ :=
  ⟨u - ⟪p, u⟫ • p, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring⟩

private theorem continuous_hemisphereProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (hp : ‖p‖ = 1) :
    Continuous (hemisphereProjection p hp) := by
  apply Continuous.subtype_mk
  change Continuous (fun u : E => u - ⟪p, u⟫ • p)
  fun_prop

private theorem hemisphereProjection_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (hp : ‖p‖ = 1) (u : E) :
    ‖hemisphereProjection p hp u‖ ^ 2 = ‖u‖ ^ 2 - ⟪p, u⟫ ^ 2 := by
  change ‖u - ⟪p, u⟫ • p‖ ^ 2 = _
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u p, norm_smul, hp,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Projection to the equatorial hyperplane gives a homeomorphism from a
closed hemisphere to the closed unit ball in dimension `d`. -/
noncomputable def negativeHemisphereHomeomorphClosedBall (d : ℕ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) (hp : ‖p‖ = 1) :
    {u : EuclideanSphereModel d // ⟪p, u.val⟫ ≤ 0} ≃ₜ EuclideanClosedBall d := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let W := (ℝ ∙ p)ᗮ
  let H := {u : EuclideanSphereModel d // ⟪p, u.val⟫ ≤ 0}
  let B := Metric.closedBall (0 : W) 1
  let P := hemisphereProjection p hp
  have hnorm (u : H) : ‖(u.val : EuclideanSphereModel d).val‖ = 1 :=
    norm_eq_of_mem_sphere u.val
  have hP (u : H) : P u.val.val ∈ B := by
    change dist (P u.val.val) 0 ≤ 1
    rw [dist_zero_right]
    have h := hemisphereProjection_norm_sq p hp u.val.val
    rw [hnorm] at h
    nlinarith [norm_nonneg (P u.val.val), sq_nonneg ⟪p, u.val.val⟫]
  let f : H → B := fun u => ⟨P u.val.val, hP u⟩
  have hf : Continuous f := ((continuous_hemisphereProjection p hp).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hP
  have hi : Function.Injective f := by
    intro u v huv
    have hproj : P u.val.val = P v.val.val := congrArg Subtype.val huv
    have hs := hemisphereProjection_norm_sq p hp u.val.val
    dsimp only [P] at hproj
    rw [hproj, hemisphereProjection_norm_sq, hnorm, hnorm] at hs
    have hinner : ⟪p, u.val.val⟫ = ⟪p, v.val.val⟫ := by
      have h := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : ⟪p, u.val.val⟫ ^ 2 =
        ⟪p, v.val.val⟫ ^ 2)
      rcases h with h | h
      · exact h
      · linarith [u.prop, v.prop]
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun z : W => (z : E)) hproj
    change u.val.val - ⟪p, u.val.val⟫ • p = v.val.val - ⟪p, v.val.val⟫ • p at he
    rw [hinner] at he
    exact sub_left_inj.mp he
  have hs : Function.Surjective f := by
    intro v
    let a : ℝ := Real.sqrt (1 - ‖v.val‖ ^ 2)
    have hav : 0 ≤ 1 - ‖v.val‖ ^ 2 := by
      have h : ‖v.val‖ ≤ 1 := by
        have hmem := v.prop
        change dist v.val 0 ≤ 1 at hmem
        rwa [dist_zero_right] at hmem
      nlinarith [norm_nonneg v.val]
    have ha : a ^ 2 = 1 - ‖v.val‖ ^ 2 := Real.sq_sqrt hav
    let u : E := v.val.val - a • p
    have hv : ⟪p, (v.val : W).val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.val.prop
    have hu : ⟪p, u⟫ = -a := by
      rw [show u = v.val.val - a • p from rfl, inner_sub_right, hv, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp]
      ring
    have hnu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        change ‖(v.val : W).val - a • p‖ ^ 2 = 1
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, hv,
          norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs, ha]
        change ‖v.val‖ ^ 2 - 2 * (a * 0) + (1 - ‖v.val‖ ^ 2) = 1
        ring
      nlinarith [norm_nonneg u]
    let t : H := ⟨⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hnu⟩,
      by rw [hu]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)⟩
    refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
    change u - ⟪p, u⟫ • p = v.val.val
    rw [hu, neg_smul]
    dsimp [u]
    abel
  have hcompact : IsCompact {u : EuclideanSphereModel d | ⟪p, u.val⟫ ≤ 0} :=
    (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).isCompact
  let : CompactSpace H := isCompact_iff_compactSpace.mp hcompact
  let e : H ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩) hf
  let : Fact (Module.finrank ℝ E = d + 1) := ⟨by simp [E]⟩
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d hp0).repr
  exact e.trans (L.toHomeomorph.subtype (fun v => by
    change dist v 0 ≤ 1 ↔ dist (L v) 0 ≤ 1
    rw [dist_zero_right, dist_zero_right, L.norm_map]))

end DaisyRips
