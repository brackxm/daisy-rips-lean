/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PuncturedSphere
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Calculus

open ContinuousMap Set
open scoped Manifold ContDiff

namespace DaisyRips

theorem sphere_norm (d : ℕ) (a : EuclideanSphereModel d) : ‖a.1‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using a.2

/-- Normalize an actual nonzero vector onto the unit sphere. -/
noncomputable def sphereNormalize {d : ℕ} (v : EuclideanSpace ℝ (Fin (d+1))) (hv : v ≠ 0) :
    EuclideanSphereModel d :=
  ⟨‖v‖⁻¹ • v,by
    change ‖‖v‖⁻¹ • v - 0‖=1
    simp only [sub_zero,norm_smul,norm_inv,norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

@[simp] theorem sphereNormalize_sphere {d : ℕ} (a : EuclideanSphereModel d)
    (h : a.1 ≠ 0) : sphereNormalize a.1 h = a := by
  apply Subtype.ext
  simp [sphereNormalize]

/-- Close interpolation to a unit vector cannot cross zero. -/
theorem sphereInterpolation_ne_zero {d : ℕ} (a : EuclideanSphereModel d)
    (b : EuclideanSpace ℝ (Fin (d+1))) (h : ‖b-a.1‖<1) (t : unitInterval) :
    (1-(t:ℝ)) • a.1+(t:ℝ) • b ≠ 0 := by
  let v := (1-(t:ℝ)) • a.1+(t:ℝ) • b
  have heq : v-a.1=(t:ℝ) • (b-a.1) := by
    dsimp [v]
    module
  have hle : ‖v-a.1‖≤‖b-a.1‖ := by
    rw [heq,norm_smul,Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  intro hz
  have hlt := hle.trans_lt h
  change v=0 at hz
  rw [hz,zero_sub,norm_neg,sphere_norm] at hlt
  exact (lt_irrefl (1:ℝ)) hlt

/-- Normalization is smooth wherever the vector map is nonzero. -/
theorem contMDiff_sphereNormalize_fromSphere {m d : ℕ}
    (v : EuclideanSphereModel m → EuclideanSpace ℝ (Fin (d+1)))
    (hv : ContMDiff (𝓡 m) 𝓘(ℝ,EuclideanSpace ℝ (Fin (d+1))) ∞ v)
    (hne : ∀ x,v x ≠ 0) :
    ContMDiff (𝓡 m) (𝓡 d) ∞ (fun x => sphereNormalize (v x) (hne x)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d+1)))=d+1) := ⟨by simp⟩
  apply ContMDiff.codRestrict_sphere
  intro x
  have hN : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (d+1)) => ‖y‖⁻¹ • y) (v x) :=
    ((contDiffAt_norm ℝ (hne x)).inv (norm_ne_zero_iff.mpr (hne x))).smul contDiffAt_id
  exact hN.comp_contMDiffAt (hv x)

/-- Normalization of a smooth nonzero vector family on the two-sphere. -/
theorem contMDiff_sphereNormalize {d : ℕ}
    (v : EuclideanSphereModel 2 → EuclideanSpace ℝ (Fin (d + 1)))
    (hv : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ v)
    (hne : ∀ x, v x ≠ 0) :
    ContMDiff (𝓡 2) (𝓡 d) ∞ (fun x => sphereNormalize (v x) (hne x)) :=
  contMDiff_sphereNormalize_fromSphere v hv hne

/-- Normalize a continuous nonzero vector family. -/
noncomputable def continuousSphereNormalize
    {X : Type*} [TopologicalSpace X] {d : ℕ}
    (v : C(X,EuclideanSpace ℝ (Fin (d+1)))) (hv : ∀ x,v x≠0) :
    C(X,EuclideanSphereModel d) :=
  ⟨fun x => sphereNormalize (v x) (hv x),
    ((v.continuous.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (hv x))).smul v.continuous).subtype_mk _⟩

/-- The actual normalized straight-line homotopy to a vector approximation. -/
noncomputable def sphereApproximationHomotopy
    {X : Type*} [TopologicalSpace X] {d : ℕ}
    (f : C(X,EuclideanSphereModel d))
    (v : C(X,EuclideanSpace ℝ (Fin (d+1))))
    (hv : ∀ x,‖v x-(f x).1‖<1) :
    Homotopy f (continuousSphereNormalize v (fun x=>by
      simpa using sphereInterpolation_ne_zero (f x) (v x) (hv x) 1)) := by
  let raw : C(unitInterval × X,EuclideanSpace ℝ (Fin (d+1))) :=
    ⟨fun z => (1-(z.1:ℝ)) • (f z.2).1+(z.1:ℝ) • v z.2,by fun_prop⟩
  let D := continuousSphereNormalize raw (fun z=>sphereInterpolation_ne_zero (f z.2) (v z.2) (hv z.2) z.1)
  refine ⟨D,?_,?_⟩
  · intro x
    apply Subtype.ext
    simp [D,continuousSphereNormalize,raw,sphereNormalize]
  · intro x
    apply Subtype.ext
    simp [D,continuousSphereNormalize,raw,sphereNormalize]

theorem sphereApproximationHomotopy_fixed
    {X : Type*} [TopologicalSpace X] {d : ℕ}
    (f : C(X,EuclideanSphereModel d))
    (v : C(X,EuclideanSpace ℝ (Fin (d+1))))
    (hv : ∀ x,‖v x-(f x).1‖<1) (p : EuclideanSphereModel d)
    (x : X) (hx : f x=p) (hvp : v x=p.1) (t : unitInterval) :
    sphereApproximationHomotopy f v hv (t,x)=p := by
  apply Subtype.ext
  have heq : (1-(t:ℝ)) • (f x).1+(t:ℝ) • v x=p.1 := by
    rw [hx,hvp]
    module
  change ‖(1-(t:ℝ)) • (f x).1+(t:ℝ) • v x‖⁻¹ •
    ((1-(t:ℝ)) • (f x).1+(t:ℝ) • v x) = p.1
  rw [heq,sphere_norm]
  simp

/-- Actual support-preserving smooth approximation of translated sphere
coordinates. In particular every original basepoint preimage is fixed exactly. -/
theorem sphereTranslated_smoothApprox_fromSphere {m : ℕ} (d : ℕ)
    (f : C(EuclideanSphereModel m,EuclideanSphereModel d)) (p : EuclideanSphereModel d) :
    ∃ g : C^∞⟮𝓡 m,EuclideanSphereModel m;𝓘(ℝ,EuclideanSpace ℝ (Fin (d+1))),
        EuclideanSpace ℝ (Fin (d+1))⟯,
      (∀ x,‖g x-((f x).1-p.1)‖ < 1/2) ∧ (∀ x,f x=p → g x=0) := by
  have hc : Continuous (fun x => (f x).1-p.1) := f.continuous.subtype_val.sub continuous_const
  obtain ⟨g,hg,hs⟩ := hc.exists_contMDiff_approx (𝓡 m) (⊤ : ℕ∞)
    (show Continuous (fun _ => (1/2:ℝ)) from continuous_const) (by intro x;norm_num)
  refine ⟨g,?_,?_⟩
  · intro x
    have h := hg x
    simpa only [dist_eq_norm] using h
  · intro x hx
    by_contra h
    have hh := hs h
    exact hh (by change (f x).1-p.1=0;rw [hx];exact sub_self _)

/-- Support-preserving smooth approximation of translated coordinates on the two-sphere. -/
theorem sphereTranslated_smoothApprox (d : ℕ)
    (f : C(EuclideanSphereModel 2, EuclideanSphereModel d)) (p : EuclideanSphereModel d) :
    ∃ g : C^∞⟮𝓡 2, EuclideanSphereModel 2; 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))),
        EuclideanSpace ℝ (Fin (d + 1))⟯,
      (∀ x, ‖g x - ((f x).1 - p.1)‖ < 1 / 2) ∧ (∀ x, f x = p → g x = 0) :=
  sphereTranslated_smoothApprox_fromSphere d f p

/-- Every sphere-valued map between Euclidean spheres has a smooth representative
homotopic to it, with all original basepoint preimages stationary. -/
theorem sphere_exists_smoothApproximation_fromSphere {m : ℕ} (d : ℕ)
    (f : C(EuclideanSphereModel m,EuclideanSphereModel d)) (p : EuclideanSphereModel d) :
    ∃ g : C^∞⟮𝓡 m,EuclideanSphereModel m;𝓡 d,EuclideanSphereModel d⟯,
      ∃ H : Homotopy f (⟨g,g.2.continuous⟩ : C(EuclideanSphereModel m,EuclideanSphereModel d)), ∀ t x,f x=p → H (t,x)=p := by
  obtain ⟨g,hg,hs⟩ := sphereTranslated_smoothApprox_fromSphere d f p
  let v : C(EuclideanSphereModel m,EuclideanSpace ℝ (Fin (d+1))) :=
    ⟨fun x=>p.1+g x,continuous_const.add g.2.continuous⟩
  have hv (x) : ‖v x-(f x).1‖<1 := by
    have heq : v x-(f x).1=g x-((f x).1-p.1) := by dsimp [v];module
    rw [heq]
    exact (hg x).trans (by norm_num)
  have hne (x) : v x ≠ 0 := by
    simpa using sphereInterpolation_ne_zero (f x) (v x) (hv x) 1
  have hvs : ContMDiff (𝓡 m) 𝓘(ℝ,EuclideanSpace ℝ (Fin (d+1))) ∞ v :=
    contMDiff_const.add g.2
  let G : C^∞⟮𝓡 m,EuclideanSphereModel m;𝓡 d,EuclideanSphereModel d⟯ :=
    ⟨fun x=>sphereNormalize (v x) (hne x),contMDiff_sphereNormalize_fromSphere v hvs hne⟩
  refine ⟨G,sphereApproximationHomotopy f v hv,?_⟩
  intro t x hx
  apply sphereApproximationHomotopy_fixed f v hv p x hx
  change p.1+g x=p.1
  rw [hs x hx,add_zero]

/-- Every sphere-valued map from the two-sphere has a smooth representative
homotopic to it, with all original basepoint preimages stationary. -/
theorem sphere_exists_smoothApproximation (d : ℕ)
    (f : C(EuclideanSphereModel 2, EuclideanSphereModel d)) (p : EuclideanSphereModel d) :
    ∃ g : C^∞⟮𝓡 2, EuclideanSphereModel 2; 𝓡 d, EuclideanSphereModel d⟯,
      ∃ H : Homotopy f (⟨g, g.2.continuous⟩ : C(EuclideanSphereModel 2, EuclideanSphereModel d)),
        ∀ t x, f x = p → H (t, x) = p :=
  sphere_exists_smoothApproximation_fromSphere d f p

end DaisyRips
