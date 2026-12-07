/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereBouquets
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Function Metric Module MeasureTheory ContinuousMap
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace DaisyRips

/-- A source stereographic chart has an actual plane of the source dimension domain. -/
noncomputable abbrev SphereStereoPlane {m : ℕ} (v : EuclideanSphereModel m) :=
  (ℝ ∙ (v.1 : EuclideanSpace ℝ (Fin (m + 1))))ᗮ

noncomputable def sphereStereoInverse {m : ℕ} (v : EuclideanSphereModel m) :
    SphereStereoPlane v → EuclideanSphereModel m :=
  stereoInvFun (norm_eq_of_mem_sphere v)

/-- The global inverse chart is smooth into the ACTUAL source sphere. -/
theorem sphereStereoInverse_contMDiff {m : ℕ} (v : EuclideanSphereModel m) :
    ContMDiff (𝓘(ℝ,SphereStereoPlane v)) (𝓡 m) 1 (sphereStereoInverse v) := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))=m+1) := ⟨by simp⟩
  have h : ContDiff ℝ 1 (fun w : SphereStereoPlane v =>
      stereoInvFunAux v.1 (w : EuclideanSpace ℝ (Fin (m + 1)))) :=
    (contDiff_stereoInvFunAux (m:=1) (v:=v.1)).comp
      (SphereStereoPlane v).subtypeL.contDiff
  exact h.contMDiff.codRestrict_sphere (n:=m)
    (fun w=>stereoInvFunAux_mem (norm_eq_of_mem_sphere v) w.2)

/-- Every source point other than the chart pole has a genuine preimage. -/
theorem sphereStereoInverse_preimage {m : ℕ} (v x : EuclideanSphereModel m) (hx : x≠v) :
    ∃ w : SphereStereoPlane v,sphereStereoInverse v w=x := by
  refine ⟨stereoToFun v.1 x.1,?_⟩
  exact stereo_left_inv (norm_eq_of_mem_sphere v)
    (fun he=>hx (Subtype.ext he))

/-- Exact finite dimension of each inverse-chart plane. -/
theorem sphereStereoPlane_finrank {m : ℕ} (v : EuclideanSphereModel m) :
    finrank ℝ (SphereStereoPlane v)=m := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))=m+1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton (n:=m) (ne_zero_of_mem_unit_sphere v)

/-- The range of an actual smooth sphere map has Hausdorff dimension at
most the source dimension. This uses two genuine global inverse charts, not a dimension
hypothesis on the continuous image. -/
theorem smoothSphere_range_dimH_le {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : EuclideanSphereModel m → F)
    (hg : ContMDiff (𝓡 m) 𝓘(ℝ,F) 1 g) : dimH (range g)≤m := by
  let v : EuclideanSphereModel m := euclideanSphereBasepoint m
  have hchart (w : EuclideanSphereModel m) :
      dimH (range (g ∘ sphereStereoInverse w))≤m := by
    have hd : Differentiable ℝ (g ∘ sphereStereoInverse w) :=
      (hg.comp (sphereStereoInverse_contMDiff w)).contDiff.differentiable_one
    simpa [sphereStereoPlane_finrank] using hd.dimH_range_le
  have hcover : range g ⊆ range (g ∘ sphereStereoInverse v) ∪
      range (g ∘ sphereStereoInverse (-v)) := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x=v
    · subst x
      have hv : v≠-v := ne_neg_of_mem_unit_sphere ℝ v
      obtain ⟨w,hw⟩ := sphereStereoInverse_preimage (-v) v hv
      exact Or.inr ⟨w,congrArg g hw⟩
    · obtain ⟨w,hw⟩ := sphereStereoInverse_preimage v x hx
      exact Or.inl ⟨w,congrArg g hw⟩
  apply (dimH_mono hcover).trans
  rw [dimH_union]
  exact max_le (hchart v) (hchart (-v))

noncomputable abbrev TwoSphereStereoPlane (v : EuclideanSphereModel 2) := SphereStereoPlane v

noncomputable abbrev twoSphereStereoInverse (v : EuclideanSphereModel 2) := sphereStereoInverse v

theorem twoSphereStereoInverse_contMDiff (v : EuclideanSphereModel 2) :
    ContMDiff (𝓘(ℝ,TwoSphereStereoPlane v)) (𝓡 2) 1 (twoSphereStereoInverse v) :=
  sphereStereoInverse_contMDiff v

theorem twoSphereStereoInverse_preimage (v x : EuclideanSphereModel 2) (hx : x ≠ v) :
    ∃ w : TwoSphereStereoPlane v, twoSphereStereoInverse v w = x :=
  sphereStereoInverse_preimage v x hx

theorem twoSphereStereoPlane_finrank (v : EuclideanSphereModel 2) :
    finrank ℝ (TwoSphereStereoPlane v) = 2 := sphereStereoPlane_finrank v

theorem smoothTwoSphere_range_dimH_le_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSphereModel 2 → F) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 g) : dimH (range g) ≤ 2 :=
  smoothSphere_range_dimH_le g hg

/-- Finite unions of actual smooth source-sphere images still have
Hausdorff dimension at most two. -/
theorem smoothTwoSphere_family_dimH_le_two {ι F : Type*} [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ι→EuclideanSphereModel 2→F)
    (hg : ∀ i,ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 (g i)) :
    dimH (⋃ i,range (g i))≤2 := by
  rw [dimH_iUnion]
  exact iSup_le (fun i=>smoothTwoSphere_range_dimH_le_two (g i) (hg i))

/-- A finite family of actual smooth S2 maps cannot fill any open subset
of a real vector space of dimension greater than two. -/
theorem smoothTwoSphere_family_dense_compl_range {ι F : Type*} [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ι→EuclideanSphereModel 2→F)
    (hg : ∀ i,ContMDiff (𝓡 2) 𝓘(ℝ,F) 1 (g i)) (hF : 2<finrank ℝ F) :
    Dense (⋃ i,range (g i))ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  exact (smoothTwoSphere_family_dimH_le_two g hg).trans_lt (by exact_mod_cast hF)

/-- Continuous linear projection onto the last `d` coordinates. -/
noncomputable def sphereTailLinear (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin d=>PiLp.proj 2 (fun _ : Fin (d + 1)=>ℝ) i.succ))

@[simp] theorem sphereTailLinear_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    sphereTailLinear d x i=x i.succ := rfl

noncomputable def sphereTail {d : ℕ} (x : EuclideanSphereModel d) :
    EuclideanSpace ℝ (Fin d) := sphereTailLinear d x.1

theorem sphereTail_contMDiff (d : ℕ) :
    ContMDiff (𝓡 d) 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) 1 (sphereTail (d := d)) := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))=d+1) := ⟨by simp⟩
  exact (sphereTailLinear d).contDiff.contMDiff.comp (contMDiff_coe_sphere (n:=d))

@[simp] theorem sphereTail_basepoint (d : ℕ) :
    sphereTail (euclideanSphereBasepoint d)=0 := by
  ext i
  simp [sphereTail,euclideanSphereBasepoint,EuclideanSpace.single]

/-- The positive first-coordinate lift of a point in the open unit ball. -/
noncomputable def spherePointFromTail {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (hy : ‖y‖<1) : EuclideanSphereModel d := by
  let a : ℝ := Real.sqrt (1-‖y‖^2)
  let z : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.cases a (fun i=>y i))
  have ha : a^2=1-‖y‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hz : ‖z‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    change a^2+(∑ i : Fin d,(y i)^2)=1
    rw [← EuclideanSpace.real_norm_sq_eq,ha]
    ring
  refine ⟨z,?_⟩
  change ‖z-0‖=1
  rw [sub_zero]
  nlinarith [norm_nonneg z]

@[simp] theorem spherePointFromTail_tail {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (hy : ‖y‖<1) : sphereTail (spherePointFromTail y hy)=y := by
  ext i
  rfl

/-- A dense complement in the tail coordinates gives an omitted point of
the sphere distinct from a prescribed point. -/
theorem sphere_exists_avoided_tail {d : ℕ} (hdim : 0 < d) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hd : Dense Sᶜ) (p : EuclideanSphereModel d) :
    ∃ c : EuclideanSphereModel d, c ≠ p ∧ sphereTail c ∉ S := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {sphereTail p}
  have hB : B.Nonempty := by
    by_cases hp : sphereTail p = 0
    · let y : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hdim⟩ : Fin d) (1 / 2)
      have hy : ‖y‖ = (1 : ℝ) / 2 := by simp [y, EuclideanSpace.single, PiLp.norm_single]
      refine ⟨y, ?_, ?_⟩
      · change dist y 0 < 1
        rw [dist_zero_right, hy]
        norm_num
      · intro he
        have h0 : y = 0 := (Set.mem_singleton_iff.mp he).trans hp
        rw [h0, norm_zero] at hy
        norm_num at hy
    · refine ⟨0, ?_, ?_⟩
      · change dist (0 : EuclideanSpace ℝ (Fin d)) 0 < 1
        simp
      · exact fun h => hp (Set.mem_singleton_iff.mp h).symm
  obtain ⟨y, hyOut, hyB⟩ := hd.exists_mem_open (Metric.isOpen_ball.sdiff isClosed_singleton) hB
  have hyNorm : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hyB.1
  refine ⟨spherePointFromTail y hyNorm, ?_, ?_⟩
  · intro he
    have hh := congrArg sphereTail he
    rw [spherePointFromTail_tail] at hh
    exact hyB.2 (Set.mem_singleton_iff.mpr hh)
  · rwa [spherePointFromTail_tail]

noncomputable abbrev sphereThreeTailLinear := sphereTailLinear 3

@[simp] theorem sphereThreeTailLinear_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    sphereThreeTailLinear x i = x i.succ := sphereTailLinear_apply x i

noncomputable abbrev sphereThreeTail (x : EuclideanSphereModel 3) := sphereTail x

theorem sphereThreeTail_contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 1 sphereThreeTail :=
  sphereTail_contMDiff 3

@[simp] theorem sphereThreeTail_basepoint : sphereThreeTail (euclideanSphereBasepoint 3) = 0 :=
  sphereTail_basepoint 3

noncomputable abbrev sphereThreePointFromTail (y : EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ < 1) :=
  spherePointFromTail y hy

@[simp] theorem sphereThreePointFromTail_tail (y : EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ < 1) :
    sphereThreeTail (sphereThreePointFromTail y hy) = y := spherePointFromTail_tail y hy

theorem sphereThree_exists_avoided_tail {S : Set (EuclideanSpace ℝ (Fin 3))} (hd : Dense Sᶜ)
    (p : EuclideanSphereModel 3) : ∃ c : EuclideanSphereModel 3, c ≠ p ∧ sphereThreeTail c ∉ S :=
  sphere_exists_avoided_tail (by decide) hd p

/-- A finite family of actual smooth two-sphere maps omits a common point
of the actual three-sphere, different from its canonical wedge point. -/
theorem smoothThreeSphere_family_exists_avoided_point {ι : Type*} [Finite ι]
    (g : ι→EuclideanSphereModel 2→EuclideanSphereModel 3)
    (hg : ∀ i,ContMDiff (𝓡 2) (𝓡 3) 1 (g i)) :
    ∃ c : EuclideanSphereModel 3,c≠euclideanSphereBasepoint 3 ∧
      ∀ i x,g i x≠c := by
  let f : ι→EuclideanSphereModel 2→EuclideanSpace ℝ (Fin 3) :=
    fun i=>sphereThreeTail ∘ g i
  have hf : ∀ i,ContMDiff (𝓡 2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 1 (f i) :=
    fun i=>sphereThreeTail_contMDiff.comp (hg i)
  have hd : Dense (⋃ i,range (f i))ᶜ :=
    smoothTwoSphere_family_dense_compl_range f hf (by simp)
  obtain ⟨c, hc, htail⟩ := sphereThree_exists_avoided_tail hd (euclideanSphereBasepoint 3)
  refine ⟨c, hc, ?_⟩
  intro i x he
  apply htail
  apply Set.mem_iUnion.mpr
  exact ⟨i, x, congrArg sphereThreeTail he⟩

end DaisyRips
