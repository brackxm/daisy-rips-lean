/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.IntegralCircleKernel
import DaisyRips.Homology.IntegralMayerVietoris
import DaisyRips.Homology.SimplexSingularComparison
import DaisyRips.Combinatorics.DiscreteClique

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v u

namespace DaisyRips

/-- The actual singular H0 augmentation is natural for actual continuous maps. -/
theorem singularH0Augmentation_naturality
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) {X Y : TopCat.{w}} (f : X ⟶ Y) :
    ((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R =
      X.singularHomology₀ε R := by
  change SSet.homologyMap (TopCat.toSSet.map f) R 0 ≫
    (TopCat.toSSet.obj Y).homology₀ε R = (TopCat.toSSet.obj X).homology₀ε R
  exact simplicialH0_augmentation_naturality R (TopCat.toSSet.map f)

theorem integralH0Augmentation_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralCoverHomologyMap f 0 ≫ Y.singularHomology₀ε (ModuleCat.of ℤ ℤ) =
      X.singularHomology₀ε (ModuleCat.of ℤ ℤ) :=
  singularH0Augmentation_naturality (ModuleCat.of ℤ ℤ) f

/-- Actual path components of discrete Bool are the two actual points. -/
noncomputable def boolZerothHomotopyEquiv : ZerothHomotopy Bool ≃ Bool where
  toFun := ZerothHomotopy.lift id (fun {a b} p => by
    simpa using TotallyDisconnectedSpace.eq_of_continuous p p.continuous
      (0 : unitInterval) (1 : unitInterval))
  invFun := ZerothHomotopy.mk
  left_inv q := by induction q; rfl
  right_inv _ := rfl

@[simp] theorem boolZerothHomotopyEquiv_mk (b : Bool) :
    boolZerothHomotopyEquiv (ZerothHomotopy.mk b) = b := rfl

/-- A concrete coproduct cocone on actual path components. False is the first
integer coordinate and true is the second. -/
private noncomputable def boolComponentsPairCofan :
    Cofan (fun _ : ZerothHomotopy Bool => ModuleCat.of ℤ ℤ) :=
  Cofan.mk (ModuleCat.of ℤ (ℤ × ℤ)) (fun q =>
    if boolZerothHomotopyEquiv q = false then
      ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
    else ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ))

/-- Its actual coproduct universal property is proved by the two coordinate
injections and linear-map addition, not supplied as an H0 principle. -/
private noncomputable def boolComponentsPairIsColimit :
    IsColimit boolComponentsPairCofan where
  desc s :=
    let f0 : ModuleCat.of ℤ ℤ ⟶ s.pt := s.ι.app (Discrete.mk (ZerothHomotopy.mk false))
    let f1 : ModuleCat.of ℤ ℤ ⟶ s.pt := s.ι.app (Discrete.mk (ZerothHomotopy.mk true))
    ModuleCat.ofHom (f0.hom.comp (LinearMap.fst ℤ ℤ ℤ) +
      f1.hom.comp (LinearMap.snd ℤ ℤ ℤ))
  fac s j := by
    rcases j with ⟨q⟩
    induction q with
    | mk b =>
      cases b <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro z <;>
        simp [boolComponentsPairCofan, ModuleCat.hom_comp, LinearMap.comp_apply]
  uniq s f h := by
    let f0 : ModuleCat.of ℤ ℤ ⟶ s.pt := s.ι.app (Discrete.mk (ZerothHomotopy.mk false))
    let f1 : ModuleCat.of ℤ ℤ ⟶ s.pt := s.ι.app (Discrete.mk (ZerothHomotopy.mk true))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rcases z with ⟨x,y⟩
    have hf : f.hom (x,0) = f0.hom x := by
      have h0 := h (Discrete.mk (ZerothHomotopy.mk false))
      change ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ≫ f = f0 at h0
      have hh := congrArg (fun q : ModuleCat.of ℤ ℤ ⟶ s.pt => q.hom x) h0
      change f.hom (x,0) = f0.hom x at hh
      exact hh
    have ht : f.hom (0,y) = f1.hom y := by
      have h1 := h (Discrete.mk (ZerothHomotopy.mk true))
      change ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) ≫ f = f1 at h1
      have hh := congrArg (fun q : ModuleCat.of ℤ ℤ ⟶ s.pt => q.hom y) h1
      change f.hom (0,y) = f1.hom y at hh
      exact hh
    change f.hom (x,y) = f0.hom x + f1.hom y
    calc
      f.hom (x,y) = f.hom (x,0) + f.hom (0,y) := by
        have hxy : (x,y) = (x,0) + (0,y) := by simp
        exact (congrArg f.hom hxy).trans (f.hom.map_add (x,0) (0,y))
      _ = _ := by rw [hf,ht]

/-- Uniqueness of actual coproducts identifies the library's coproduct over
actual Bool path components with the actual integer product module. -/
private noncomputable def boolComponentsPairIso :
    (∐ fun _ : ZerothHomotopy Bool => ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso boolComponentsPairIsColimit

private theorem boolComponentsPairIso_ι (q : ZerothHomotopy Bool) :
    Sigma.ι (fun _ : ZerothHomotopy Bool => ModuleCat.of ℤ ℤ) q ≫
      boolComponentsPairIso.hom = boolComponentsPairCofan.inj q :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom
    boolComponentsPairIsColimit (Discrete.mk q)

private theorem boolComponentsPairIso_comp_sum :
    boolComponentsPairIso.hom ≫ integralPairSum =
      Sigma.desc (fun _ : ZerothHomotopy Bool => 𝟙 (ModuleCat.of ℤ ℤ)) := by
  apply Sigma.hom_ext
  intro q
  rw [←Category.assoc, boolComponentsPairIso_ι, Sigma.ι_comp_desc]
  induction q with
  | mk b =>
    cases b <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro z <;>
      simp [boolComponentsPairCofan, ModuleCat.hom_comp, integralPairSum]

/-- This is an isomorphism of the actual library singular H0 of discrete Bool
with the actual product of two integer modules. -/
noncomputable def integralBoolH0Iso :
    integralCoverHomology (TopCat.of Bool) 0 ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
  ((TopCat.of Bool).singularHomology₀Iso (ModuleCat.of ℤ ℤ)).trans boolComponentsPairIso

/-- Under the genuine H0 identification the actual augmentation is addition. -/
theorem integralBoolH0Iso_hom_comp_sum :
    integralBoolH0Iso.hom ≫ integralPairSum =
      (TopCat.of Bool).singularHomology₀ε (ModuleCat.of ℤ ℤ) := by
  simp only [integralBoolH0Iso, Iso.trans_hom, Category.assoc]
  rw [boolComponentsPairIso_comp_sum, TopCat.singularHomology₀Iso_sigma_desc_id]

end DaisyRips
