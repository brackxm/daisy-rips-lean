/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SphereOpenCoverHomology
import DaisyRips.Topology.PositiveRadiusHomotopy
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

open ContinuousMap CategoryTheory AlgebraicTopology

namespace DaisyRips

/-- The actual sphere with both opposite poles removed. -/
abbrev SphereDoublePuncture (d : ℕ) :=
  ↥(sphereNorthComplement d ∩ sphereSouthComplement d)

/-- The Euclidean orthogonal hyperplane used by stereographic projection. -/
noncomputable abbrev SpherePoleHyperplane (d : ℕ) :=
  (ℝ ∙ (euclideanSphereBasepoint d).val)ᗮ

theorem puncturedSphereHomeomorph_antipode (d : ℕ) :
    puncturedSphereHomeomorph d (euclideanSphereBasepoint d)
      ⟨euclideanSphereAntipode d, Ne.symm (euclideanSphere_poles_ne d)⟩ = 0 := by
  change stereographic (norm_eq_of_mem_sphere (euclideanSphereBasepoint d))
    (-(euclideanSphereBasepoint d)) = 0
  exact stereographic_apply_neg _

/-- Flattening the two genuine subspace conditions introduces no geometric
identification. -/
noncomputable def sphereDoublePunctureNestedHomeomorph (d : ℕ) :
    SphereDoublePuncture d ≃ₜ
      {x : PuncturedSphere d (euclideanSphereBasepoint d) //
        x.val ≠ euclideanSphereAntipode d} where
  toFun x := ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩
  invFun x := ⟨x.val.val,⟨x.val.prop,x.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Stereographic projection identifies the double puncture with the actual
punctured orthogonal vector space. -/
noncomputable def sphereDoublePunctureVectorHomeomorph (d : ℕ) :
    SphereDoublePuncture d ≃ₜ ({0}ᶜ : Set (SpherePoleHyperplane d)) := by
  let e := puncturedSphereHomeomorph d (euclideanSphereBasepoint d)
  let a : PuncturedSphere d (euclideanSphereBasepoint d) :=
    ⟨euclideanSphereAntipode d, Ne.symm (euclideanSphere_poles_ne d)⟩
  have ha : e a = 0 := puncturedSphereHomeomorph_antipode d
  have hiff (x : PuncturedSphere d (euclideanSphereBasepoint d)) :
      x.val ≠ euclideanSphereAntipode d ↔ e x ∈ ({0}ᶜ : Set (SpherePoleHyperplane d)) := by
    change x.val ≠ a.val ↔ e x ≠ 0
    rw [←ha, e.injective.ne_iff]
    exact ⟨fun h hx => h (congrArg Subtype.val hx), fun h hx => h (Subtype.ext hx)⟩
  exact (sphereDoublePunctureNestedHomeomorph d).trans (e.subtype hiff)

/-- Genuine polar coordinates on the double puncture, including the empty
intersection case in dimension zero. -/
noncomputable def sphereDoublePuncturePolarHomeomorph (d : ℕ) :
    SphereDoublePuncture d ≃ₜ
      (Metric.sphere (0 : SpherePoleHyperplane d) 1 × Set.Ioi (0 : ℝ)) :=
  (sphereDoublePunctureVectorHomeomorph d).trans
    (homeomorphUnitSphereProd (SpherePoleHyperplane d))

/-- Projecting polar coordinates gives an actual homotopy equivalence;
no nonemptiness assumption on the orthogonal sphere is needed. -/
noncomputable def sphereDoublePunctureHyperplaneHomotopyEquiv (d : ℕ) :
    SphereDoublePuncture d ≃ₕ Metric.sphere (0 : SpherePoleHyperplane d) 1 :=
  (sphereDoublePuncturePolarHomeomorph d).toHomotopyEquiv.trans
    (positiveRadiusHomotopyEquiv _)

/-- A genuine orthonormal basis identifies the hyperplane unit sphere in
ambient dimension d+2 with the ordinary Euclidean d-sphere. -/
noncomputable def spherePoleHyperplaneSphereHomeomorph (d : ℕ) :
    Metric.sphere (0 : SpherePoleHyperplane (d+1)) 1 ≃ₜ EuclideanSphereModel d := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d+1)+1))) = (d+1)+1) :=
    ⟨by simp⟩
  have hv : (euclideanSphereBasepoint (d+1)).val ≠ 0 := by
    intro h
    have hh := norm_eq_of_mem_sphere (euclideanSphereBasepoint (d+1))
    rw [h, norm_zero] at hh
    norm_num at hh
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d+1) hv).repr
  exact e.toHomeomorph.subtype (fun x => by
    change ‖x - 0‖ = 1 ↔ ‖e x - 0‖ = 1
    simp only [sub_zero, e.norm_map])

/-- The actual double puncture of S^(d+1) has the homotopy type of the actual
ordinary Euclidean d-sphere. -/
noncomputable def sphereDoublePunctureLowerSphereHomotopyEquiv (d : ℕ) :
    SphereDoublePuncture (d+1) ≃ₕ EuclideanSphereModel d :=
  (sphereDoublePunctureHyperplaneHomotopyEquiv (d+1)).trans
    (spherePoleHyperplaneSphereHomeomorph d).toHomotopyEquiv

/-- Actual integral sphere homology dimension shift, obtained from the genuine
pole-cover connecting isomorphism and the proved lower-sphere equivalence.
Both homology degrees must be positive; no H1 base computation is assumed. -/
noncomputable def euclideanSphereIntegralHomologyShiftIso (d n m : ℕ)
    (h : m+1=n) (hn : n ≠ 0) (hm : m ≠ 0) :
    integralCoverHomology (TopCat.of (EuclideanSphereModel (d+1))) n ≅
      integralCoverHomology (TopCat.of (EuclideanSphereModel d)) m :=
  (spherePoleCoverHomologyIso (d+1) n m h hn hm).trans
    (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℤ ℤ) m
      (sphereDoublePunctureLowerSphereHomotopyEquiv d))

/-- A concrete reduction of the actual ordinary 3-sphere's singular H3 to
the actual circle's singular H1. This states no numeric rank or circle base
calculation. -/
noncomputable def threeSphereThirdHomologyIsoCircleFirst :
    integralCoverHomology (TopCat.of (EuclideanSphereModel 3)) 3 ≅
      integralCoverHomology (TopCat.of (EuclideanSphereModel 1)) 1 :=
  (euclideanSphereIntegralHomologyShiftIso 2 3 2 rfl (by omega) (by omega)).trans
    (euclideanSphereIntegralHomologyShiftIso 1 2 1 rfl (by omega) (by omega))

end DaisyRips
