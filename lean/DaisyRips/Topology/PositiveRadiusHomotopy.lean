/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Tactic.FunProp

open ContinuousMap

universe u

namespace DaisyRips

/-- The actual point of the positive real ray used by the section. -/
def positiveRadiusOne : Set.Ioi (0 : ℝ) :=
  ⟨(1 : ℝ), by change (0 : ℝ) < 1; exact zero_lt_one⟩

@[simp] theorem positiveRadiusOne_coe : (positiveRadiusOne : ℝ) = 1 := rfl

/-- The actual projection from a space times the strictly positive real ray. -/
def positiveRadiusProjection (A : Type u) [TopologicalSpace A] :
    C(A × Set.Ioi (0 : ℝ), A) :=
  ⟨Prod.fst, continuous_fst⟩

/-- The actual section at radius one; it requires no point of A. -/
def positiveRadiusSection (A : Type u) [TopologicalSpace A] :
    C(A, A × Set.Ioi (0 : ℝ)) :=
  ⟨fun a => (a, positiveRadiusOne),
    continuous_id.prodMk
      (continuous_const : Continuous (fun _ : A => positiveRadiusOne))⟩

@[simp] theorem positiveRadiusProjection_apply (A : Type u) [TopologicalSpace A]
    (x : A × Set.Ioi (0 : ℝ)) : positiveRadiusProjection A x = x.1 := rfl

@[simp] theorem positiveRadiusProjection_section (A : Type u) [TopologicalSpace A]
    (a : A) : positiveRadiusProjection A (positiveRadiusSection A a) = a := rfl

/-- The radius interpolation stays in the positive ray at every time,
including both endpoints. The other coordinate stays fixed. -/
def positiveRadiusHomotopy (A : Type u) [TopologicalSpace A] :
    Homotopy ((positiveRadiusSection A).comp (positiveRadiusProjection A))
      (ContinuousMap.id (A × Set.Ioi (0 : ℝ))) where
  toFun z := (z.2.1, ⟨(1 - (z.1 : ℝ)) + (z.1 : ℝ) * (z.2.2 : ℝ), by
    by_cases ht : (z.1 : ℝ) < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (mul_nonneg z.1.property.1 z.2.2.property.le)
    · have he : (z.1 : ℝ) = 1 :=
        le_antisymm z.1.property.2 (le_of_not_gt ht)
      simpa only [he, sub_self, zero_add, one_mul] using z.2.2.property⟩)
  continuous_toFun := by fun_prop
  map_zero_left x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [positiveRadiusSection, positiveRadiusProjection, positiveRadiusOne]
  map_one_left x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp

/-- The homotopy is stationary on the actual radius-one section. -/
@[simp] theorem positiveRadiusHomotopy_section (A : Type u) [TopologicalSpace A]
    (t : unitInterval) (a : A) :
    positiveRadiusHomotopy A (t, positiveRadiusSection A a) = positiveRadiusSection A a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (t : ℝ)) + (t : ℝ) * 1 = 1
    rw [mul_one, sub_add_cancel]

/-- Actual projection and radius-one section give a homotopy equivalence.
It is valid for every topological space, including the empty space. -/
def positiveRadiusHomotopyEquiv (A : Type u) [TopologicalSpace A] :
    (A × Set.Ioi (0 : ℝ)) ≃ₕ A where
  toFun := positiveRadiusProjection A
  invFun := positiveRadiusSection A
  left_inv := ⟨positiveRadiusHomotopy A⟩
  right_inv := by
    change (ContinuousMap.id A).Homotopic (ContinuousMap.id A)
    exact ⟨Homotopy.refl _⟩

@[simp] theorem positiveRadiusHomotopyEquiv_apply (A : Type u) [TopologicalSpace A]
    (x : A × Set.Ioi (0 : ℝ)) : positiveRadiusHomotopyEquiv A x = x.1 := rfl

@[simp] theorem positiveRadiusHomotopyEquiv_symm_apply (A : Type u) [TopologicalSpace A]
    (a : A) : (positiveRadiusHomotopyEquiv A).symm a = (a, positiveRadiusOne) := rfl

end DaisyRips
