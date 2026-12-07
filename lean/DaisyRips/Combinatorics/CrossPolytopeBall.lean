/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.CrossPolytope
import DaisyRips.Topology.AttachmentPushout
import DaisyRips.Topology.StarConeTopology
import DaisyRips.Topology.ClosedHemisphere

open Finset SimpleGraph
open scoped Classical
open scoped RealInnerProductSpace

namespace DaisyRips

noncomputable section

private abbrev AxisSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private def axisOnes (d : ℕ) : AxisSpace d := WithLp.toLp 2 fun _ => 1

@[simp]
private theorem axisOnes_apply (d : ℕ) (i : Fin (d + 1)) : axisOnes d i = 1 := rfl

private def axisMean {d : ℕ} (u : AxisSpace d) : ℝ := (∑ i, u i) / (d + 1 : ℝ)

private def axisMinimum {d : ℕ} (u : AxisSpace d) : ℝ :=
  univ.inf' univ_nonempty u

private theorem axisMinimum_le {d : ℕ} (u : AxisSpace d) (i : Fin (d + 1)) :
    axisMinimum u ≤ u i := inf'_le _ (mem_univ i)

private theorem axisMinimum_exists {d : ℕ} (u : AxisSpace d) :
    ∃ i, u i = axisMinimum u := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin (d + 1)))) univ_nonempty u
  exact ⟨i, hi.symm⟩

private theorem continuous_axisMean (d : ℕ) : Continuous (axisMean : AxisSpace d → ℝ) :=
  (continuous_finsetSum _ (fun i _ => PiLp.continuous_apply 2 _ i)).div_const _

private theorem continuous_axisMinimum (d : ℕ) : Continuous (axisMinimum : AxisSpace d → ℝ) :=
  Continuous.finset_inf'_apply univ_nonempty (fun i _ => PiLp.continuous_apply 2 _ i)

private theorem axisMean_add_ones {d : ℕ} (u : AxisSpace d) (c : ℝ) :
    axisMean (u + c • axisOnes d) = axisMean u + c := by
  unfold axisMean
  simp only [PiLp.add_apply, PiLp.smul_apply, axisOnes_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, add_div]
  congr 1
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem axisMinimum_add_ones {d : ℕ} (u : AxisSpace d) (c : ℝ) :
    axisMinimum (u + c • axisOnes d) = axisMinimum u + c := by
  let v := u + c • axisOnes d
  have h (i : Fin (d + 1)) : v i = u i + c := by simp [v, PiLp.add_apply, PiLp.smul_apply]
  obtain ⟨i, hi⟩ := axisMinimum_exists u
  obtain ⟨j, hj⟩ := axisMinimum_exists v
  apply le_antisymm
  · rw [← hi, ← h]
    exact axisMinimum_le v i
  · rw [← hj, h]
    exact add_le_add_left (axisMinimum_le u j) c

private theorem axisMean_smul {d : ℕ} (c : ℝ) (u : AxisSpace d) :
    axisMean (c • u) = c * axisMean u := by
  unfold axisMean
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private theorem axisMinimum_smul {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (u : AxisSpace d) :
    axisMinimum (c • u) = c * axisMinimum u := by
  obtain ⟨i, hi⟩ := axisMinimum_exists u
  obtain ⟨j, hj⟩ := axisMinimum_exists (c • u)
  apply le_antisymm
  · rw [← hi]
    exact axisMinimum_le _ i
  · rw [← hj]
    change c * axisMinimum u ≤ c * u j
    exact mul_le_mul_of_nonneg_left (axisMinimum_le u j) hc

/-- Shift all coordinates by the same amount so that the mean becomes
the former minimum. The inverse shifts by the opposite amount. -/
private def facetShear (d : ℕ) : AxisSpace d ≃ AxisSpace d where
  toFun u := u + (axisMinimum u - axisMean u) • axisOnes d
  invFun v := v + (axisMean v - axisMinimum v) • axisOnes d
  left_inv u := by
    dsimp only
    rw [axisMean_add_ones, axisMinimum_add_ones, add_assoc, ← add_smul]
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  right_inv v := by
    dsimp only
    rw [axisMean_add_ones, axisMinimum_add_ones, add_assoc, ← add_smul]
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private theorem continuous_facetShear (d : ℕ) : Continuous (facetShear d) :=
  continuous_id.add (((continuous_axisMinimum d).sub (continuous_axisMean d)).smul continuous_const)

private theorem facetShear_mean {d : ℕ} (u : AxisSpace d) :
    axisMean (facetShear d u) = axisMinimum u := by
  change axisMean (u + (axisMinimum u - axisMean u) • axisOnes d) = _
  rw [axisMean_add_ones]
  ring

private theorem facetShear_smul (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (u : AxisSpace d) :
    facetShear d (c • u) = c • facetShear d u := by
  change c • u + (axisMinimum (c • u) - axisMean (c • u)) • axisOnes d =
    c • (u + (axisMinimum u - axisMean u) • axisOnes d)
  rw [axisMinimum_smul c hc, axisMean_smul, smul_add, smul_smul, mul_sub]

private theorem facetShear_zero (d : ℕ) : facetShear d 0 = 0 := by
  simpa using facetShear_smul d 0 le_rfl (0 : AxisSpace d)

private def sphereFacetShear (d : ℕ) : C(EuclideanSphereModel d, EuclideanSphereModel d) := by
  have hn (u : EuclideanSphereModel d) : ‖facetShear d u.val‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ← facetShear_zero d]
    exact (facetShear d).injective.ne (by
      intro h
      have hh := norm_eq_of_mem_sphere u
      rw [h, norm_zero] at hh
      norm_num at hh)
  refine ⟨fun u => ⟨‖facetShear d u.val‖⁻¹ • facetShear d u.val, ?_⟩, ?_⟩
  · change ‖‖facetShear d u.val‖⁻¹ • facetShear d u.val - 0‖ = 1
    rw [sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn u)]
  · have h : Continuous (fun u : EuclideanSphereModel d => facetShear d u.val) :=
      (continuous_facetShear d).comp continuous_subtype_val
    exact ((h.norm.inv₀ hn).smul h).subtype_mk _

private theorem sphereFacetShear_bijective (d : ℕ) : Function.Bijective (sphereFacetShear d) := by
  let F := facetShear d
  have hpos (v : AxisSpace d) (h : v ≠ 0) : 0 < ‖F v‖ :=
    norm_pos_iff.mpr (by rw [← facetShear_zero d]; exact F.injective.ne h)
  constructor
  · intro u v huv
    have hu := norm_eq_of_mem_sphere u
    have hv := norm_eq_of_mem_sphere v
    have hnu : u.val ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    have hnv : v.val ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
    let r : ℝ := ‖F u.val‖ * ‖F v.val‖⁻¹
    have hr : 0 < r := mul_pos (hpos _ hnu) (inv_pos.mpr (hpos _ hnv))
    have h := congrArg (fun z : EuclideanSphereModel d => ‖F u.val‖ • z.val) huv
    change ‖F u.val‖ • (‖F u.val‖⁻¹ • F u.val) =
      ‖F u.val‖ • (‖F v.val‖⁻¹ • F v.val) at h
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (hpos _ hnu).ne', one_smul] at h
    change F u.val = r • F v.val at h
    have he : u.val = r • v.val := F.injective (h.trans (facetShear_smul d r hr.le _).symm)
    have hnorm := congrArg norm he
    rw [norm_smul, hu, hv, mul_one, Real.norm_eq_abs, abs_of_pos hr] at hnorm
    exact Subtype.ext (by simpa only [← hnorm, one_smul] using he)
  · intro v
    let u := F.symm v.val
    have hv := norm_eq_of_mem_sphere v
    have hu : u ≠ 0 := by
      intro he
      have h := F.apply_symm_apply v.val
      change F u = v.val at h
      rw [he, facetShear_zero d] at h
      rw [← h, norm_zero] at hv
      norm_num at hv
    let r := ‖u‖⁻¹
    have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hu)
    let w : EuclideanSphereModel d := ⟨r • u, by
      change ‖r • u - 0‖ = 1
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)⟩
    refine ⟨w, Subtype.ext ?_⟩
    change ‖F (r • u)‖⁻¹ • F (r • u) = v.val
    rw [facetShear_smul d r hr.le u, F.apply_symm_apply]
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]

private def axisPole (d : ℕ) : AxisSpace d := ‖axisOnes d‖⁻¹ • axisOnes d

private theorem axisOnes_ne_zero (d : ℕ) : axisOnes d ≠ 0 := by
  intro h
  have hh := congrArg (fun u : AxisSpace d => u 0) h
  norm_num [axisOnes_apply, PiLp.zero_apply] at hh

private theorem axisPole_norm (d : ℕ) : ‖axisPole d‖ = 1 := by
  rw [axisPole, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (axisOnes_ne_zero d))]

private theorem positive_mul_nonpos_iff {a b : ℝ} (ha : 0 < a) : a * b ≤ 0 ↔ b ≤ 0 := by
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ ha : a * b ≤ a * 0 ↔ b ≤ 0)

private theorem axisPole_inner_nonpos_iff {d : ℕ} (u : AxisSpace d) :
    ⟪axisPole d, u⟫ ≤ 0 ↔ axisMean u ≤ 0 := by
  have h : ⟪axisOnes d, u⟫ = ∑ i, u i := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply]
  rw [axisPole, real_inner_smul_left, h, axisMean,
    positive_mul_nonpos_iff (inv_pos.mpr (norm_pos_iff.mpr (axisOnes_ne_zero d))),
    div_eq_mul_inv, mul_comm (∑ i, u i),
    positive_mul_nonpos_iff (inv_pos.mpr (by positivity : 0 < (d + 1 : ℝ)))]

private def sphereFacetShearHomeomorph (d : ℕ) :
    EuclideanSphereModel d ≃ₜ EuclideanSphereModel d :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (sphereFacetShear d) (sphereFacetShear_bijective d))
    (sphereFacetShear d).continuous

private theorem sphereFacetShearHomeomorph_mem_hemisphere (d : ℕ) (u : EuclideanSphereModel d) :
    (∃ i, u.val i ≤ 0) ↔ ⟪axisPole d, (sphereFacetShearHomeomorph d u).val⟫ ≤ 0 := by
  rw [axisPole_inner_nonpos_iff]
  change (∃ i, u.val i ≤ 0) ↔
    axisMean (‖facetShear d u.val‖⁻¹ • facetShear d u.val) ≤ 0
  have hn : ‖facetShear d u.val‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ← facetShear_zero d]
    exact (facetShear d).injective.ne (by
      intro h
      have hh := norm_eq_of_mem_sphere u
      rw [h, norm_zero] at hh
      norm_num at hh)
  rw [axisMean_smul, facetShear_mean, positive_mul_nonpos_iff
    (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hn.symm))]
  refine ⟨fun ⟨i, hi⟩ => (axisMinimum_le _ i).trans hi, fun h => ?_⟩
  obtain ⟨i, hi⟩ := axisMinimum_exists u.val
  exact ⟨i, hi ▸ h⟩

/-- Deleting the interior of the positive facet gives the closed ball.
The signed sphere coordinates put that interior in the positive orthant,
and the sphere homeomorphism carries its complement to a closed hemisphere. -/
def crossPolytope_withoutPositiveFacet_homeomorphClosedBall (d : ℕ) :
    realizationOnFaces (cliqueComplex (crossPolytopeGraph d))
      (fun S => ¬ ((univ : Finset (Fin (d + 1))).image (fun i => (i, true))) ⊆ S) ≃ₜ
      EuclideanClosedBall d := by
  let e := crossPolytopeSphereHomeomorph d
  have he (u : CrossPolytopeRealization d) :
      (¬ ((univ : Finset (Fin (d + 1))).image (fun i => (i, true))) ⊆ u.val.weights.support) ↔
        ∃ i, (e u).val i ≤ 0 := by
    change (¬ _ ⊆ u.val.weights.support) ↔ ∃ i, (crossPolytopeSphereMap d u).val i ≤ 0
    simp only [Finset.image_subset_iff, Finset.mem_univ, true_implies, Finsupp.mem_support_iff]
    push Not
    refine exists_congr fun i => ?_
    have hn := norm_pos_iff.mpr (crossPolytopeSigned_ne_zero d u)
    change u.val.weights (i, true) = 0 ↔ ‖crossPolytopeSigned d u‖⁻¹ * crossPolytopeSigned d u i ≤ 0
    rw [positive_mul_nonpos_iff (inv_pos.mpr hn), ← crossPolytopeSigned_pos]
    exact max_eq_right_iff
  exact (e.subtype he).trans (((sphereFacetShearHomeomorph d).subtype
    (sphereFacetShearHomeomorph_mem_hemisphere d)).trans
    (negativeHemisphereHomeomorphClosedBall d (axisPole d) (axisPole_norm d)))

/-- A sign change on the coordinate axes carries the positive facet to any facet. -/
theorem crossPolytopeFacet_normalizingIso (d : ℕ) {F : Finset (Fin (d + 1) × Bool)}
    (hF : F ∈ cliqueComplex (crossPolytopeGraph d)) (hcard : F.card = d + 1) :
    ∃ e : crossPolytopeGraph d ≃g crossPolytopeGraph d,
      (Finset.univ : Finset (Fin (d + 1))).image (fun i => e (i, true)) = F := by
  let G := crossPolytopeGraph d
  let p (x : F) := x.val.1
  have hp : Function.Injective p := fun x y he => by
    by_contra hn
    exact hF.2 x.prop y.prop (fun h => hn (Subtype.ext h)) he
  let w : F ≃ Fin (d + 1) := Equiv.ofBijective p
    ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp, by simpa only [Fintype.card_coe, Fintype.card_fin]⟩)
  let s (i : Fin (d + 1)) := (w.symm i).val.2
  let eV : (Fin (d + 1) × Bool) ≃ (Fin (d + 1) × Bool) :=
    ⟨fun v => (v.1, if v.2 then s v.1 else !s v.1),
      fun v => (v.1, if v.2 then s v.1 else !s v.1),
      fun ⟨i, b⟩ => by cases b <;> cases hs : s i <;> simp [hs],
      fun ⟨i, b⟩ => by cases b <;> cases hs : s i <;> simp [hs]⟩
  let U := (Finset.univ : Finset (Fin (d + 1))).image fun i => (i, true)
  have he : U.image eV = F := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hi : (w.symm i).val.1 = i := w.apply_symm_apply i
      have hk : eV (i, true) = (w.symm i).val := Prod.ext hi.symm rfl
      rw [hk]
      exact (w.symm i).prop
    · intro hx
      let i := w ⟨x, hx⟩
      have hi : (w.symm i : F) = ⟨x, hx⟩ := w.symm_apply_apply _
      refine Finset.mem_image.mpr ⟨(i, true), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      change (i, s i) = x
      exact Prod.ext rfl (congrArg (fun v : F => v.val.2) hi)
  let e : G ≃g G := ⟨eV, by intro x y; rfl⟩
  refine ⟨e, ?_⟩
  rw [← he, Finset.image_image]
  rfl

/-- The complement of the interior of any cross-polytope facet is a closed ball. -/
def crossPolytope_withoutFacet_homeomorphClosedBall (d : ℕ) {F : Finset (Fin (d + 1) × Bool)}
    (hF : F ∈ cliqueComplex (crossPolytopeGraph d)) (hcard : F.card = d + 1) :
    realizationOnFaces (cliqueComplex (crossPolytopeGraph d)) (fun S => ¬ F ⊆ S) ≃ₜ
      EuclideanClosedBall d := by
  let g := (crossPolytopeFacet_normalizingIso d hF hcard).choose
  have hg := (crossPolytopeFacet_normalizingIso d hF hcard).choose_spec
  let U := (univ : Finset (Fin (d + 1))).image fun i => (i, true)
  have he : U.image g = F := by
    unfold U
    rw [Finset.image_image]
    exact hg
  let e := realizationOnFacesHomeomorphOfIso (cliqueComplexIsoOfGraphIso g)
    (fun S => ¬ U ⊆ S) (fun S => ¬ F ⊆ S) (fun S => by
      change (¬ U ⊆ S) ↔ ¬ F ⊆ S.image g
      rw [← he, Finset.image_subset_image_iff g.injective])
  exact e.symm.trans (crossPolytope_withoutPositiveFacet_homeomorphClosedBall d)

/-- The cross-polytope facet complement admits a homeomorphism to a closed ball. -/
theorem crossPolytope_withoutFacet_isClosedBall
    (d : ℕ) {F : Finset (Fin (d + 1) × Bool)}
    (hF : F ∈ cliqueComplex (crossPolytopeGraph d)) (hcard : F.card = d + 1) :
    Nonempty (realizationOnFaces (cliqueComplex (crossPolytopeGraph d))
      (fun S => ¬ F ⊆ S) ≃ₜ EuclideanClosedBall d) :=
  ⟨crossPolytope_withoutFacet_homeomorphClosedBall d hF hcard⟩

/-- The complement of a facet interior in an induced cross-polytope is
homeomorphic to a closed ball when realized inside a larger complex. -/
def realizationOnFaces_crossPolytope_withoutFacet_homeomorphClosedBall
    {V : Type*} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (e : Fin (d + 1) × Bool ↪ V)
    (hFaces : ∀ F, F.image e ∈ K ↔ F ∈ cliqueComplex (crossPolytopeGraph d))
    {U : Finset V} (hU : U ∈ K) (hCard : U.card = d + 1)
    (hRange : (U : Set V) ⊆ Set.range e) :
    realizationOnFaces K (fun F => (F : Set V) ⊆ Set.range e ∧ ¬ U ⊆ F) ≃ₜ EuclideanClosedBall d := by
  let S := (Finset.univ : Finset (Fin (d + 1) × Bool)).filter fun v => e v ∈ U
  have he : S.image e = U := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hv).2
    · intro hx
      obtain ⟨v, rfl⟩ := hRange hx
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hc : S.card = d + 1 := by rw [← Finset.card_image_of_injective S e.injective, he, hCard]
  have hS : S ∈ cliqueComplex (crossPolytopeGraph d) := (hFaces S).mp (he.symm ▸ hU)
  let j := realizationMap e (fun F hF => (hFaces F).mpr hF)
  let E := (isEmbedding_realizationMap e e.injective (fun F hF => (hFaces F).mpr hF)).toHomeomorph
  have hSet : Set.range j = {x : geometricRealization K | (x.val.weights.support : Set V) ⊆ Set.range e} := by
    ext x
    exact realizationMap_range_iff e e.injective hFaces x
  let T := E.trans (Homeomorph.setCongr hSet)
  let R := T.subtype (p := fun x => ¬ S ⊆ x.val.weights.support)
    (q := fun x => ¬ U ⊆ x.val.val.weights.support) (fun x => by
      change (¬ S ⊆ x.val.weights.support) ↔ ¬ U ⊆ (j x).val.weights.support
      rw [← he, realizationMap_support, Finset.image_subset_image_iff e.injective])
  let J : {x : {x : geometricRealization K | (x.val.weights.support : Set V) ⊆ Set.range e} //
        ¬ U ⊆ x.val.val.weights.support} ≃ₜ
      realizationOnFaces K (fun F => (F : Set V) ⊆ Set.range e ∧ ¬ U ⊆ F) :=
    ⟨⟨fun x => ⟨x.val.val, x.val.prop, x.prop⟩, fun x => ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩,
      fun _ => rfl, fun _ => rfl⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  exact (R.trans J).symm.trans (crossPolytope_withoutFacet_homeomorphClosedBall d hS hc)

/-- The induced facet complement in the ambient realization admits a closed-ball homeomorphism. -/
theorem realizationOnFaces_crossPolytope_withoutFacet_isClosedBall.{u}
    {V : Type u} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (e : Fin (d + 1) × Bool ↪ V)
    (hFaces : ∀ F, F.image e ∈ K ↔ F ∈ cliqueComplex (crossPolytopeGraph d))
    {U : Finset V} (hU : U ∈ K) (hCard : U.card = d + 1)
    (hRange : (U : Set V) ⊆ Set.range e) :
    Nonempty.{u + 1} (realizationOnFaces K (fun F => (F : Set V) ⊆ Set.range e ∧ ¬ U ⊆ F) ≃ₜ
      EuclideanClosedBall d) :=
  ⟨realizationOnFaces_crossPolytope_withoutFacet_homeomorphClosedBall
    K d e hFaces hU hCard hRange⟩

end

end DaisyRips
