/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MeridianCircle

open ContinuousMap

namespace DaisyRips

noncomputable abbrev EuclideanUnitDisk (d : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) 1

noncomputable def diskOrigin (d : ℕ) : EuclideanUnitDisk d := ⟨0,by simp⟩

noncomputable def sphereDiskBase (d : ℕ) : C(EuclideanSphereModel d,EuclideanUnitDisk d) :=
  ⟨fun a => ⟨a.1,by
    change ‖a.1-0‖≤1
    have h := a.2
    simpa only [Metric.mem_sphere,dist_zero_right,sub_zero] using le_of_eq h⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Radial coordinates give an actual continuous contraction of the sphere's
inclusion in its closed unit ball. -/
noncomputable def sphereDiskConeHomotopy (d : ℕ) :
    Homotopy (sphereDiskBase d) (ContinuousMap.const _ (diskOrigin d)) := by
  let f : C(unitInterval × EuclideanSphereModel d,EuclideanUnitDisk d) :=
    ⟨fun z => ⟨(1-(z.1:ℝ)) • z.2.1,by
      have hn : ‖z.2.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.2.2
      change ‖(1-(z.1:ℝ)) • z.2.1-0‖≤1
      rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr z.1.2.2),hn,mul_one]
      linarith [z.1.2.1]⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine ⟨f,?_,?_⟩
  · intro a
    apply Subtype.ext
    simp [f,sphereDiskBase]
  · intro a
    apply Subtype.ext
    simp [f,diskOrigin]

noncomputable def coneDiskComparison (d : ℕ) : C(IntervalCone (EuclideanSphereModel d),EuclideanUnitDisk d) :=
  intervalConeDesc _ _ (sphereDiskConeHomotopy d)

@[simp] theorem coneDiskComparison_cylinder (d : ℕ) (t : unitInterval) (a : EuclideanSphereModel d) :
    (coneDiskComparison d (intervalConeCylinder (t,a))).1 = (1-(t:ℝ)) • a.1 := rfl

@[simp] theorem coneDiskComparison_apex (d : ℕ) :
    coneDiskComparison d (intervalConeApex _) = diskOrigin d := rfl

@[simp] theorem coneDiskComparison_cylinder_norm (d : ℕ) (t : unitInterval) (a : EuclideanSphereModel d) :
    ‖(coneDiskComparison d (intervalConeCylinder (t,a))).1‖ = 1-(t:ℝ) := by
  rw [coneDiskComparison_cylinder,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  have hn : ‖a.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.2
  rw [hn,mul_one]

/-- Norm recovers the cone height; division away from the origin recovers the
sphere coordinate. Apex and zero-radius cases are handled separately. -/
theorem coneDiskComparison_bijective (d : ℕ) : Function.Bijective (coneDiskComparison d) := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro z
    refine Quot.inductionOn y ?_
    intro w h
    cases z with
    | inl z =>
      rcases z with ⟨t,a⟩
      cases w with
      | inl w =>
        rcases w with ⟨s,b⟩
        change coneDiskComparison d (intervalConeCylinder (t,a)) =
          coneDiskComparison d (intervalConeCylinder (s,b)) at h
        have ht : t=s := by
          apply Subtype.ext
          have hn := congrArg (fun z : EuclideanUnitDisk d => ‖z.1‖) h
          rw [coneDiskComparison_cylinder_norm,coneDiskComparison_cylinder_norm] at hn
          linarith
        subst s
        by_cases ht1 : t=1
        · subst t
          exact (Quot.sound (IntervalConeRel.tip a)).trans (Quot.sound (IntervalConeRel.tip b)).symm
        · have hn : 1-(t:ℝ)≠0 := by
            intro hh
            apply ht1
            apply Subtype.ext
            change (t:ℝ)=1
            linarith
          have hab : a=b := by
            apply Subtype.ext
            have hh := congrArg Subtype.val h
            exact (smul_right_injective _ hn) hh
          subst b
          rfl
      | inr u =>
        cases u
        change coneDiskComparison d (intervalConeCylinder (t,a)) = diskOrigin d at h
        have ht : t=1 := by
          apply Subtype.ext
          change (t:ℝ)=1
          have hn := congrArg (fun z : EuclideanUnitDisk d => ‖z.1‖) h
          rw [coneDiskComparison_cylinder_norm] at hn
          change 1-(t:ℝ)=‖(0 : EuclideanSpace ℝ (Fin (d+1)))‖ at hn
          simp only [norm_zero] at hn
          linarith
        subst t
        exact Quot.sound (IntervalConeRel.tip a)
    | inr u =>
      cases u
      cases w with
      | inl w =>
        rcases w with ⟨t,a⟩
        change diskOrigin d = coneDiskComparison d (intervalConeCylinder (t,a)) at h
        have ht : t=1 := by
          apply Subtype.ext
          change (t:ℝ)=1
          have hn := congrArg (fun z : EuclideanUnitDisk d => ‖z.1‖) h.symm
          rw [coneDiskComparison_cylinder_norm] at hn
          change 1-(t:ℝ)=‖(0 : EuclideanSpace ℝ (Fin (d+1)))‖ at hn
          simp only [norm_zero] at hn
          linarith
        subst t
        exact (Quot.sound (IntervalConeRel.tip a)).symm
      | inr u => cases u;rfl
  · intro y
    by_cases hy : y.1=0
    · refine ⟨intervalConeApex _,?_⟩
      apply Subtype.ext
      exact hy.symm
    · have hn : ‖y.1‖≠0 := norm_ne_zero_iff.mpr hy
      let a : EuclideanSphereModel d := ⟨‖y.1‖⁻¹ • y.1,by
        change ‖‖y.1‖⁻¹ • y.1-0‖=1
        simp only [sub_zero,norm_smul,norm_inv,norm_norm]
        exact inv_mul_cancel₀ hn⟩
      let t : unitInterval := ⟨1-‖y.1‖,by
        have hh : ‖y.1‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.2
        constructor <;> linarith [norm_nonneg y.1]⟩
      refine ⟨intervalConeCylinder (t,a),?_⟩
      apply Subtype.ext
      change (1-(1-‖y.1‖)) • (‖y.1‖⁻¹ • y.1) = y.1
      rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ hn,one_smul]

/-- The standard cone on the actual Euclidean sphere is homeomorphic to its
closed unit ball, including the separately retained apex at the origin. -/
noncomputable def sphereConeDiskHomeomorph (d : ℕ) :
    IntervalCone (EuclideanSphereModel d) ≃ₜ EuclideanUnitDisk d :=
  (Equiv.ofBijective (coneDiskComparison d) (coneDiskComparison_bijective d)).toHomeomorphOfContinuousClosed (coneDiskComparison d).continuous (coneDiskComparison d).continuous.isClosedMap

@[simp] theorem sphereConeDiskHomeomorph_apex (d : ℕ) :
    sphereConeDiskHomeomorph d (intervalConeApex _) = diskOrigin d := rfl

/-- A genuine continuous homotopy of cone maps, uniformly fixing the apex. -/
noncomputable def intervalConeMapHomotopy {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f g : C(A,B)} (H : Homotopy f g) :
    Homotopy (intervalConeMap f) (intervalConeMap g) := by
  let F : C(unitInterval × (unitInterval × A),IntervalCone B) :=
    intervalConeCylinder.comp ⟨fun z => (z.2.1,H (z.1,z.2.2)),
      (continuous_fst.comp continuous_snd).prodMk
        (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  let D := intervalConeFamilyDesc F (ContinuousMap.const _ (intervalConeApex B)) (by
    intro t a
    exact Quot.sound (IntervalConeRel.tip (H (t,a))))
  refine ⟨D,?_,?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl z => exact congrArg (fun b => intervalConeCylinder (z.1,b)) (H.map_zero_left z.2)
    | inr u => cases u;rfl
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl z => exact congrArg (fun b => intervalConeCylinder (z.1,b)) (H.map_one_left z.2)
    | inr u => cases u;rfl

@[simp] theorem intervalConeMapHomotopy_apex {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f g : C(A,B)} (H : Homotopy f g) (t : unitInterval) :
    intervalConeMapHomotopy H (t,intervalConeApex A) = intervalConeApex B := rfl

@[simp] theorem sphereConeDiskHomeomorph_base (d : ℕ) (a : EuclideanSphereModel d) :
    sphereConeDiskHomeomorph d (intervalConeBase a) = sphereDiskBase d a := by
  apply Subtype.ext
  change (1-(0:ℝ)) • a.1 = a.1
  simp

theorem intervalConeMap_id (A : Type*) [TopologicalSpace A] :
    intervalConeMap (ContinuousMap.id A) = ContinuousMap.id (IntervalCone A) := by
  apply ContinuousMap.ext
  intro q
  refine Quot.inductionOn q ?_
  intro z
  cases z <;> rfl

/-- Every homotopy of sphere maps lifts to a radial-norm-preserving cone
homotopy; this is a theorem about the actual cone coordinates. -/
theorem coneDiskComparison_homotopy_norm (d : ℕ)
    {f g : C(EuclideanSphereModel d,EuclideanSphereModel d)} (H : Homotopy f g)
    (s : unitInterval) (q : IntervalCone (EuclideanSphereModel d)) :
    ‖(coneDiskComparison d (intervalConeMapHomotopy H (s,q))).1‖ = ‖(coneDiskComparison d q).1‖ := by
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl z =>
    exact (coneDiskComparison_cylinder_norm d z.1 (H (s,z.2))).trans
      (coneDiskComparison_cylinder_norm d z.1 z.2).symm
  | inr u => cases u;rfl

noncomputable def circleDiskFold : C(EuclideanUnitDisk 1,EuclideanUnitDisk 1) :=
  (⟨sphereConeDiskHomeomorph 1,(sphereConeDiskHomeomorph 1).continuous⟩ :
    C(IntervalCone (EuclideanSphereModel 1),EuclideanUnitDisk 1)).comp
      ((intervalConeMap meridianCircleFold).comp
        ⟨(sphereConeDiskHomeomorph 1).symm,(sphereConeDiskHomeomorph 1).symm.continuous⟩)

/-- The actual circle homotopy extends continuously across the disk by cone
coordinates, avoiding any separate continuity assumption at radius zero. -/
noncomputable def circleDiskHomotopy :
    Homotopy (ContinuousMap.id (EuclideanUnitDisk 1)) circleDiskFold := by
  let e := sphereConeDiskHomeomorph 1
  let K := intervalConeMapHomotopy meridianCircleHomotopy
  let D : C(unitInterval × EuclideanUnitDisk 1,EuclideanUnitDisk 1) :=
    (⟨e,e.continuous⟩ : C(IntervalCone (EuclideanSphereModel 1),EuclideanUnitDisk 1)).comp
      (K.toContinuousMap.comp ⟨fun z => (z.1,e.symm z.2),
        continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩)
  refine ⟨D,?_,?_⟩
  · intro y
    change e (K (0,e.symm y)) = y
    calc
      e (K (0,e.symm y)) = e (intervalConeMap (ContinuousMap.id _) (e.symm y)) :=
        congrArg e (K.map_zero_left (e.symm y))
      _ = y := by
        rw [intervalConeMap_id]
        exact e.apply_symm_apply y
  · intro y
    change e (K (1,e.symm y)) = _
    exact congrArg e (K.map_one_left (e.symm y))

/-- The radial extension preserves radius exactly throughout the homotopy. -/
theorem circleDiskHomotopy_norm (s : unitInterval) (y : EuclideanUnitDisk 1) :
    ‖(circleDiskHomotopy (s,y)).1‖=‖y.1‖ := by
  change ‖(coneDiskComparison 1 (intervalConeMapHomotopy meridianCircleHomotopy
    (s,(sphereConeDiskHomeomorph 1).symm y))).1‖=‖y.1‖
  rw [coneDiskComparison_homotopy_norm]
  exact congrArg (fun z : EuclideanUnitDisk 1 => ‖z.1‖)
    ((sphereConeDiskHomeomorph 1).apply_symm_apply y)

/-- On the disk boundary the extension is exactly the original circle
homotopy, not merely another map with the same endpoint behavior. -/
theorem circleDiskHomotopy_sphere (s : unitInterval) (a : EuclideanSphereModel 1) :
    circleDiskHomotopy (s,sphereDiskBase 1 a) = sphereDiskBase 1 (meridianCircleHomotopy (s,a)) := by
  have he : (sphereConeDiskHomeomorph 1).symm (sphereDiskBase 1 a) = intervalConeBase a := by
    apply (sphereConeDiskHomeomorph 1).injective
    rw [Homeomorph.apply_symm_apply,sphereConeDiskHomeomorph_base]
  change sphereConeDiskHomeomorph 1
    (intervalConeMapHomotopy meridianCircleHomotopy
      (s,(sphereConeDiskHomeomorph 1).symm (sphereDiskBase 1 a))) = _
  rw [he]
  exact sphereConeDiskHomeomorph_base 1 (meridianCircleHomotopy (s,a))

@[simp] theorem circleDiskHomotopy_origin (s : unitInterval) :
    circleDiskHomotopy (s,diskOrigin 1) = diskOrigin 1 := by
  have he : (sphereConeDiskHomeomorph 1).symm (diskOrigin 1) = intervalConeApex _ := by
    apply (sphereConeDiskHomeomorph 1).injective
    rw [Homeomorph.apply_symm_apply,sphereConeDiskHomeomorph_apex]
  change sphereConeDiskHomeomorph 1
    (intervalConeMapHomotopy meridianCircleHomotopy
      (s,(sphereConeDiskHomeomorph 1).symm (diskOrigin 1))) = _
  rw [he,intervalConeMapHomotopy_apex,sphereConeDiskHomeomorph_apex]

@[simp] theorem circleDiskHomotopy_point (s : unitInterval) :
    circleDiskHomotopy (s,sphereDiskBase 1 (euclideanSphereBasepoint 1)) =
      sphereDiskBase 1 (euclideanSphereBasepoint 1) := by
  rw [circleDiskHomotopy_sphere,meridianCircleHomotopy_point]

end DaisyRips
