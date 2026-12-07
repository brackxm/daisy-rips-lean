/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

open CategoryTheory

namespace DaisyRips

/-- The actual sum map on two copies of the integers. -/
noncomputable def integralPairSum :
    ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)

@[simp] theorem integralPairSum_apply (x : ℤ × ℤ) :
    integralPairSum x = x.1 + x.2 := rfl

/-- The actual signed sum map arising from the two connected cover pieces. -/
noncomputable def integralCircleSignedSum :
    ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom
    ((LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod
      (-(LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)))

@[simp] theorem integralCircleSignedSum_apply (x : ℤ × ℤ) :
    integralCircleSignedSum x = (x.1 + x.2, -(x.1 + x.2)) := rfl

theorem integralCircleSignedSum_comp_fst :
    integralCircleSignedSum ≫ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) =
      integralPairSum := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem integralCircleSignedSum_comp_snd :
    integralCircleSignedSum ≫ ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ) =
      -integralPairSum := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Exactness and an actual monomorphism identify the source with the
anti-diagonal kernel; its first coordinate is genuinely bijective. -/
theorem integralCircleKernel_first_bijective {A : ModuleCat.{0} ℤ}
    (f : A ⟶ ModuleCat.of ℤ (ℤ × ℤ)) [Mono f]
    (hz : f ≫ integralCircleSignedSum = 0)
    (hex : (ShortComplex.mk f integralCircleSignedSum hz).Exact) :
    Function.Bijective ((LinearMap.fst ℤ ℤ ℤ).comp f.hom) := by
  let S := ShortComplex.mk f integralCircleSignedSum hz
  constructor
  · intro x y h
    change (f x).1 = (f y).1 at h
    have hx := congrArg Prod.fst (S.zero_apply x)
    have hy := congrArg Prod.fst (S.zero_apply y)
    change (f x).1 + (f x).2 = 0 at hx
    change (f y).1 + (f y).2 = 0 at hy
    apply (ModuleCat.mono_iff_injective f).mp inferInstance
    exact Prod.ext h (by omega)
  · intro z
    have hp : S.g (z, -z) = 0 := by
      change (z + -z, -(z + -z)) = (0, 0)
      simp
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp hex (z, -z) hp
    refine ⟨x, ?_⟩
    change (f x).1 = z
    exact congrArg Prod.fst hx

/-- A concrete integral kernel calculation, with no splitting or homology
computation supplied as a premise. -/
noncomputable def integralCircleKernelIso {A : ModuleCat.{0} ℤ}
    (f : A ⟶ ModuleCat.of ℤ (ℤ × ℤ)) [Mono f]
    (hz : f ≫ integralCircleSignedSum = 0)
    (hex : (ShortComplex.mk f integralCircleSignedSum hz).Exact) :
    A ≅ ModuleCat.of ℤ ℤ :=
  (LinearEquiv.ofBijective ((LinearMap.fst ℤ ℤ ℤ).comp f.hom)
    (integralCircleKernel_first_bijective f hz hex)).toModuleIso

@[simp] theorem integralCircleKernelIso_hom_apply {A : ModuleCat.{0} ℤ}
    (f : A ⟶ ModuleCat.of ℤ (ℤ × ℤ)) [Mono f]
    (hz : f ≫ integralCircleSignedSum = 0)
    (hex : (ShortComplex.mk f integralCircleSignedSum hz).Exact) (x : A) :
    (integralCircleKernelIso f hz hex).hom x = (f x).1 := rfl

end DaisyRips
