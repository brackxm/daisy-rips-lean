/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BasedHomotopy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Affine

open ContinuousMap Set

namespace DaisyRips

/-- The sphere with one specified point removed. -/
abbrev PuncturedSphere (d : ℕ) (a : EuclideanSphereModel d) :=
  {x : EuclideanSphereModel d // x ≠ a}

/-- Stereographic projection is an actual homeomorphism of the punctured sphere
onto a real vector space. The omitted point may be any sphere point. -/
noncomputable def puncturedSphereHomeomorph (d : ℕ) (a : EuclideanSphereModel d) :
    PuncturedSphere d a ≃ₜ (ℝ ∙ a.1)ᗮ := by
  let e := stereographic (norm_eq_of_mem_sphere a)
  have hs : e.source = {x : EuclideanSphereModel d | x ≠ a} := by
    ext x
    simp [e]
  exact (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target _)).trans (Homeomorph.Set.univ _)))

/-- A concrete contraction to any retained point, obtained by affine contraction
in stereographic coordinates. It stays fixed at that point at every time. -/
noncomputable def puncturedSphereContraction (d : ℕ) (a p : EuclideanSphereModel d)
    (hp : p ≠ a) :
    Homotopy (ContinuousMap.id (PuncturedSphere d a))
      (ContinuousMap.const _ (⟨p,hp⟩ : PuncturedSphere d a)) := by
  let e := puncturedSphereHomeomorph d a
  let f : C(PuncturedSphere d a,(ℝ ∙ a.1)ᗮ) := ⟨e,e.continuous⟩
  let g : C((ℝ ∙ a.1)ᗮ,PuncturedSphere d a) := ⟨e.symm,e.symm.continuous⟩
  let H := (Homotopy.refl g).comp (Homotopy.affine f (ContinuousMap.const _ (e ⟨p,hp⟩)))
  refine ⟨H.toContinuousMap,?_,?_⟩
  · intro x
    exact (H.map_zero_left x).trans (e.symm_apply_apply x)
  · intro x
    exact (H.map_one_left x).trans (e.symm_apply_apply ⟨p,hp⟩)

@[simp] theorem puncturedSphereContraction_point (d : ℕ) (a p : EuclideanSphereModel d)
    (hp : p ≠ a) (t : unitInterval) :
    puncturedSphereContraction d a p hp (t,⟨p,hp⟩) = ⟨p,hp⟩ := by
  change (puncturedSphereHomeomorph d a).symm
    (AffineMap.lineMap ((puncturedSphereHomeomorph d a) ⟨p,hp⟩)
      ((puncturedSphereHomeomorph d a) ⟨p,hp⟩) (t : ℝ)) = _
  simp

/-- An actual omitted image point is enough for nullhomotopy; this statement
makes no dimension or approximation claim about arbitrary maps. -/
theorem sphereMap_nullhomotopic_of_omitted_point
    {X : Type*} [TopologicalSpace X] (d : ℕ)
    (f : C(X,EuclideanSphereModel d)) (a p : EuclideanSphereModel d)
    (hp : p ≠ a) (hf : ∀ x, f x ≠ a) : f.Nullhomotopic := by
  let f' : C(X,PuncturedSphere d a) := ⟨fun x => ⟨f x,hf x⟩,f.continuous.subtype_mk _⟩
  let i : C(PuncturedSphere d a,EuclideanSphereModel d) := ⟨Subtype.val,continuous_subtype_val⟩
  exact ⟨p,⟨(Homotopy.refl i).comp ((puncturedSphereContraction d a p hp).compContinuousMap f')⟩⟩

end DaisyRips
