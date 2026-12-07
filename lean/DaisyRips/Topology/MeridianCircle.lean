/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ReducedBouquets

open ContinuousMap

namespace DaisyRips

noncomputable def meridianFoldX (x y : ℝ) : ℝ := if 0 ≤ y then 1 else x^2-y^2
noncomputable def meridianFoldY (x y : ℝ) : ℝ := if 0 ≤ y then 0 else 2*x*y

theorem meridianFold_unit (x y : ℝ) (h : x^2+y^2=1) :
    meridianFoldX x y ^ 2 + meridianFoldY x y ^ 2 = 1 := by
  by_cases hy : 0 ≤ y
  · simp [meridianFoldX,meridianFoldY,hy]
  · simp only [meridianFoldX,meridianFoldY,ite_eq_right hy]
    calc
      (x^2-y^2)^2+(2*x*y)^2 = (x^2+y^2)^2 := by ring
      _ = 1 := by rw [h]; norm_num

noncomputable def meridianRawX (t x y : ℝ) : ℝ := (1-t)*x+t*meridianFoldX x y
noncomputable def meridianRawY (t x y : ℝ) : ℝ :=
  (1-t)*y+t*meridianFoldY x y+t*(1-t)*(1-x)

/-- The algebraic fold homotopy never passes through zero. The positive bump
avoids the antipodal cancellation of naive straight-line interpolation. -/
theorem meridianRaw_ne_zero (t x y : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : x^2+y^2=1) : meridianRawX t x y ≠ 0 ∨ meridianRawY t x y ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hX,hY⟩
  by_cases ht : t=0
  · subst t
    simp [meridianRawX,meridianRawY] at hX hY
    nlinarith
  by_cases ht' : t=1
  · subst t
    simp [meridianRawX,meridianRawY] at hX hY
    have hf := meridianFold_unit x y hu
    rw [hX,hY] at hf
    norm_num at hf
  have htpos : 0<t := lt_of_le_of_ne ht0 (Ne.symm ht)
  have htlt : t<1 := lt_of_le_of_ne ht1 ht'
  have hxle : x ≤ 1 := by nlinarith [sq_nonneg y,sq_nonneg (x-1)]
  by_cases hy : 0 ≤ y
  · have hYY : (1-t)*y+t*(1-t)*(1-x)=0 := by
      simpa [meridianRawY,meridianFoldY,hy] using hY
    by_cases hx : x=1
    · simp [meridianRawX,meridianFoldX,hy,hx] at hX
    · have hxlt : x<1 := lt_of_le_of_ne hxle hx
      have hp : 0<t*(1-t)*(1-x) :=
        mul_pos (mul_pos htpos (sub_pos.mpr htlt)) (sub_pos.mpr hxlt)
      have hn : 0≤(1-t)*y := mul_nonneg (sub_nonneg.mpr ht1) hy
      linarith
  · have hyneg : y<0 := lt_of_not_ge hy
    let a := (1-t)+2*t*x
    have hXX : x*a=t := by
      have hmul := congrArg (fun z : ℝ => t*z) hu
      simp only [meridianRawX,meridianFoldX,ite_eq_right hy] at hX
      dsimp [a]
      nlinarith
    have hYY : y*a+t*(1-t)*(1-x)=0 := by
      simp only [meridianRawY,meridianFoldY,ite_eq_right hy] at hY
      dsimp [a]
      nlinarith
    by_cases hx : x<0
    · have ha : a<0 := by
        by_contra h
        have hn := mul_nonpos_of_nonpos_of_nonneg hx.le (le_of_not_gt h)
        linarith
      have hp : 0<y*a := mul_pos_of_neg_of_neg hyneg ha
      have hn : 0≤t*(1-t)*(1-x) :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hxle)
      linarith
    · have hx0 : 0≤x := le_of_not_gt hx
      have hxlt : x<1 := by nlinarith [sq_pos_of_neg hyneg]
      have hybound : y ≤ x-1 := by
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxle)]
      have ha : 0≤a := by dsimp [a]; nlinarith [mul_nonneg ht0 hx0]
      have hmul := mul_le_mul_of_nonneg_right hybound ha
      have hp : 0<(1-x)*((1-t)^2+2*t*x) := by
        apply mul_pos (sub_pos.mpr hxlt)
        have hsq : 0<(1-t)^2 := sq_pos_of_pos (sub_pos.mpr htlt)
        nlinarith [mul_nonneg ht0 hx0]
      have hid : (x-1)*a+t*(1-t)*(1-x) = -((1-x)*((1-t)^2+2*t*x)) := by
        dsimp [a]
        ring
      linarith

/-- Exact two-coordinate equation for the actual Euclidean circle. -/
theorem euclideanCircle_coords (a : EuclideanSphereModel 1) : (a.1 0)^2+(a.1 1)^2=1 := by
  have h : ‖a.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.2
  have hs := EuclideanSpace.real_norm_sq_eq a.1
  rw [h,Fin.sum_univ_two] at hs
  simpa using hs.symm

theorem continuous_meridianFoldX :
    Continuous (fun a : EuclideanSphereModel 1 => meridianFoldX (a.1 0) (a.1 1)) := by
  unfold meridianFoldX
  apply continuous_if_le continuous_const (by fun_prop) continuous_const.continuousOn
    (by fun_prop : Continuous (fun a : EuclideanSphereModel 1 => (a.1 0)^2-(a.1 1)^2)).continuousOn
  intro a h
  have hh := euclideanCircle_coords a
  nlinarith

theorem continuous_meridianFoldY :
    Continuous (fun a : EuclideanSphereModel 1 => meridianFoldY (a.1 0) (a.1 1)) := by
  unfold meridianFoldY
  apply continuous_if_le continuous_const (by fun_prop) continuous_const.continuousOn
    (by fun_prop : Continuous (fun a : EuclideanSphereModel 1 => 2*(a.1 0)*(a.1 1))).continuousOn
  intro a h
  simp [← h]

noncomputable def meridianCircleFold : C(EuclideanSphereModel 1,EuclideanSphereModel 1) := by
  let v (a : EuclideanSphereModel 1) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![meridianFoldX (a.1 0) (a.1 1),meridianFoldY (a.1 0) (a.1 1)]
  have hn (a : EuclideanSphereModel 1) : ‖v a‖=1 := by
    have hs : ‖v a‖^2=1 := by
      simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,v] using
        meridianFold_unit (a.1 0) (a.1 1) (euclideanCircle_coords a)
    nlinarith [norm_nonneg (v a)]
  refine ⟨fun a => ⟨v a,by simpa only [Metric.mem_sphere,dist_zero_right] using hn a⟩,?_⟩
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_meridianFoldX
  · exact continuous_meridianFoldY

noncomputable def meridianCircleRaw : C(unitInterval × EuclideanSphereModel 1,EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun z => WithLp.toLp 2 ![meridianRawX z.1 (z.2.1 0) (z.2.1 1),
    meridianRawY z.1 (z.2.1 0) (z.2.1 1)],?_⟩
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : unitInterval × EuclideanSphereModel 1 =>
      (1-(z.1:ℝ))*(z.2.1 0)+(z.1:ℝ)*meridianFoldX (z.2.1 0) (z.2.1 1))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (by fun_prop)).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_meridianFoldX.comp continuous_snd))
  · change Continuous (fun z : unitInterval × EuclideanSphereModel 1 =>
      (1-(z.1:ℝ))*(z.2.1 1)+(z.1:ℝ)*meridianFoldY (z.2.1 0) (z.2.1 1)+
        (z.1:ℝ)*(1-(z.1:ℝ))*(1-z.2.1 0))
    have hf := continuous_meridianFoldY.comp (continuous_snd : Continuous
      (fun z : unitInterval × EuclideanSphereModel 1 => z.2))
    fun_prop

theorem meridianCircleRaw_ne_zero (z : unitInterval × EuclideanSphereModel 1) :
    meridianCircleRaw z ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have hh := meridianRaw_ne_zero z.1 (z.2.1 0) (z.2.1 1) z.1.2.1 z.1.2.2 (euclideanCircle_coords z.2)
  exact hh.elim (fun h => h h0) (fun h => h h1)

/-- Normalizing the nonzero algebraic interpolation gives a genuine continuous
circle map throughout the entire homotopy parameter. -/
noncomputable def meridianCircleHomotopyMap : C(unitInterval × EuclideanSphereModel 1,EuclideanSphereModel 1) := by
  let v := meridianCircleRaw
  have hn (z) : ‖v z‖≠0 := norm_ne_zero_iff.mpr (meridianCircleRaw_ne_zero z)
  refine ⟨fun z => ⟨‖v z‖⁻¹ • v z,?_⟩,?_⟩
  · change ‖‖v z‖⁻¹ • v z - 0‖=1
    simp only [sub_zero,norm_smul,norm_inv,norm_norm]
    exact inv_mul_cancel₀ (hn z)
  · apply Continuous.subtype_mk
    exact (v.continuous.norm.inv₀ hn).smul v.continuous

theorem meridianCircleRaw_zero (a : EuclideanSphereModel 1) : meridianCircleRaw (0,a)=a.1 := by
  ext i
  fin_cases i <;> simp [meridianCircleRaw,meridianRawX,meridianRawY]

theorem meridianCircleRaw_one (a : EuclideanSphereModel 1) :
    meridianCircleRaw (1,a)=(meridianCircleFold a).1 := by
  ext i
  fin_cases i <;> simp [meridianCircleRaw,meridianRawX,meridianRawY,meridianCircleFold]

noncomputable def meridianCircleHomotopy : Homotopy (ContinuousMap.id (EuclideanSphereModel 1)) meridianCircleFold := by
  refine ⟨meridianCircleHomotopyMap,?_,?_⟩
  · intro a
    apply Subtype.ext
    change ‖meridianCircleRaw (0,a)‖⁻¹ • meridianCircleRaw (0,a) = a.1
    rw [meridianCircleRaw_zero]
    have hn : ‖a.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.2
    rw [hn,inv_one,one_smul]
  · intro a
    apply Subtype.ext
    change ‖meridianCircleRaw (1,a)‖⁻¹ • meridianCircleRaw (1,a) = (meridianCircleFold a).1
    rw [meridianCircleRaw_one]
    have hn : ‖(meridianCircleFold a).1‖=1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using (meridianCircleFold a).2
    rw [hn,inv_one,one_smul]

/-- The upper semicircle is collapsed to the canonical point by the endpoint
map, rather than by an assumed contraction premise. -/
theorem meridianCircleFold_upper (a : EuclideanSphereModel 1) (ha : 0≤a.1 1) :
    meridianCircleFold a = euclideanSphereBasepoint 1 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [meridianCircleFold,meridianFoldX,meridianFoldY,ha,
    euclideanSphereBasepoint,EuclideanSpace.single]

theorem meridianCircleRaw_point (t : unitInterval) :
    meridianCircleRaw (t,euclideanSphereBasepoint 1) = (euclideanSphereBasepoint 1).1 := by
  ext i
  fin_cases i <;>
    simp [meridianCircleRaw,meridianRawX,meridianRawY,meridianFoldX,meridianFoldY,
      euclideanSphereBasepoint,EuclideanSpace.single]

/-- The south/canonical point is fixed throughout the actual homotopy. -/
@[simp] theorem meridianCircleHomotopy_point (t : unitInterval) :
    meridianCircleHomotopy (t,euclideanSphereBasepoint 1) = euclideanSphereBasepoint 1 := by
  apply Subtype.ext
  change ‖meridianCircleRaw (t,euclideanSphereBasepoint 1)‖⁻¹ •
    meridianCircleRaw (t,euclideanSphereBasepoint 1) = (euclideanSphereBasepoint 1).1
  rw [meridianCircleRaw_point]
  have hn : ‖(euclideanSphereBasepoint 1).1‖=1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using (euclideanSphereBasepoint 1).2
  rw [hn,inv_one,one_smul]

/-- Every intermediate map carries the upper semicircle into itself. Together
with the endpoint and fixed-point identities this is its explicit relative
contraction inside a homotopy defined on the entire actual circle. -/
theorem meridianCircleHomotopy_upper (t : unitInterval) (a : EuclideanSphereModel 1)
    (ha : 0≤a.1 1) : 0≤(meridianCircleHomotopy (t,a)).1 1 := by
  have hu := euclideanCircle_coords a
  have hx : a.1 0 ≤ 1 := by nlinarith [sq_nonneg (a.1 1),sq_nonneg (a.1 0-1)]
  have hy : 0≤meridianRawY t (a.1 0) (a.1 1) := by
    simp only [meridianRawY,meridianFoldY,ite_eq_left ha,mul_zero,add_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ha)
      (mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) (sub_nonneg.mpr hx))
  change 0≤‖meridianCircleRaw (t,a)‖⁻¹ * meridianRawY t (a.1 0) (a.1 1)
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hy

end DaisyRips
