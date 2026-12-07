/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SpherePoleReduction
import DaisyRips.Combinatorics.DiscreteClique
import DaisyRips.Homology.IntegralHomologyZeroMaps
import DaisyRips.Homology.IntegralHomologyModels
import Mathlib.Algebra.Category.ModuleCat.Biproducts

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

namespace DaisyRips

/-- The actual double puncture of the ordinary circle has the homotopy type
of the discrete two-point space, using the already proved geometric maps. -/
noncomputable def circleDoublePunctureBoolHomotopyEquiv :
    SphereDoublePuncture 1 ≃ₕ Bool :=
  (sphereDoublePunctureLowerSphereHomotopyEquiv 0).trans
    boolZeroSphereHomeomorph.symm.toHomotopyEquiv

/-- Actual integral H0 transport along the genuine double-puncture equivalence. -/
noncomputable def circleDoublePunctureHomologyZeroIso :
    integralCoverHomology (TopCat.of (SphereDoublePuncture 1)) 0 ≅
      integralCoverHomology (TopCat.of Bool) 0 :=
  singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 0
    circleDoublePunctureBoolHomotopyEquiv

@[simp] theorem circleDoublePunctureHomologyZeroIso_hom :
    circleDoublePunctureHomologyZeroIso.hom =
      integralCoverHomologyMap (TopCat.ofHom circleDoublePunctureBoolHomotopyEquiv.toFun) 0 := rfl

/-- The H0 isomorphism of the first actual open pole complement is its
actual augmentation, not an independently chosen group identification. -/
noncomputable def circleNorthHomologyZeroIso :
    integralCoverHomology (TopCat.of ↥(sphereNorthComplement 1)) 0 ≅ ModuleCat.of ℤ ℤ := by
  let : ContractibleSpace ↥(sphereNorthComplement 1) := sphereNorthComplement_contractible 1
  exact singularHomologyZeroIsoOfPathConnected (ModuleCat.of ℤ ℤ) ↥(sphereNorthComplement 1)

noncomputable def circleSouthHomologyZeroIso :
    integralCoverHomology (TopCat.of ↥(sphereSouthComplement 1)) 0 ≅ ModuleCat.of ℤ ℤ := by
  let : ContractibleSpace ↥(sphereSouthComplement 1) := sphereSouthComplement_contractible 1
  exact singularHomologyZeroIsoOfPathConnected (ModuleCat.of ℤ ℤ) ↥(sphereSouthComplement 1)

@[simp] theorem circleNorthHomologyZeroIso_hom :
    circleNorthHomologyZeroIso.hom =
      (TopCat.of ↥(sphereNorthComplement 1)).singularHomology₀ε (ModuleCat.of ℤ ℤ) := rfl

@[simp] theorem circleSouthHomologyZeroIso_hom :
    circleSouthHomologyZeroIso.hom =
      (TopCat.of ↥(sphereSouthComplement 1)).singularHomology₀ε (ModuleCat.of ℤ ℤ) := rfl

/-- The actual circle connecting morphism is injective, since positive
homology of both genuine contractible cover pieces vanishes. -/
theorem circleMayerVietorisConnecting_mono :
    Mono (integralMayerVietorisConnecting (TopCat.of (EuclideanSphereModel 1))
      (sphereNorthComplement 1) (sphereSouthComplement 1)
      (sphereNorthComplement_open 1) (sphereSouthComplement_open 1)
      (spherePoleComplements_cover 1) 1 0 rfl) := by
  let X := TopCat.of (EuclideanSphereModel 1)
  let U := sphereNorthComplement 1
  let V := sphereSouthComplement 1
  let : ContractibleSpace ↥U := sphereNorthComplement_contractible 1
  let : ContractibleSpace ↥V := sphereSouthComplement_contractible 1
  have hU := isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) 1 ↥U (by omega)
  have hV := isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) 1 ↥V (by omega)
  have hm : IsZero (integralCoverHomology (TopCat.of U) 1 ⊞
      integralCoverHomology (TopCat.of V) 1) := (biprod_isZero_iff _ _).mpr ⟨hU,hV⟩
  exact (integralMayerVietoris_exactAtSpace X U V (sphereNorthComplement_open 1)
    (sphereSouthComplement_open 1) (spherePoleComplements_cover 1) 1 0 rfl).mono_g
      (hm.eq_of_src _ 0)

/-- Genuine singular H0 of the actual ordinary Euclidean zero-sphere,
identified with the actual product of two integer modules. -/
noncomputable def zeroSphereIntegralHomologyZeroIso :
    integralCoverHomology (TopCat.of (EuclideanSphereModel 0)) 0 ≅
      ModuleCat.of ℤ (ℤ × ℤ) :=
  (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 0
    boolZeroSphereHomeomorph.symm.toHomotopyEquiv).trans integralBoolH0Iso

/-- The actual two-component H0 group of the circle intersection, transported
through the genuine geometric equivalence. -/
noncomputable def circleIntersectionHomologyZeroIso :
    integralCoverHomology (TopCat.of (SphereDoublePuncture 1)) 0 ≅
      ModuleCat.of ℤ (ℤ × ℤ) :=
  circleDoublePunctureHomologyZeroIso.trans integralBoolH0Iso

theorem circleIntersectionHomologyZeroIso_hom_comp_sum :
    circleIntersectionHomologyZeroIso.hom ≫ integralPairSum =
      (TopCat.of (SphereDoublePuncture 1)).singularHomology₀ε (ModuleCat.of ℤ ℤ) := by
  rw [circleIntersectionHomologyZeroIso, Iso.trans_hom, Category.assoc,
    integralBoolH0Iso_hom_comp_sum, circleDoublePunctureHomologyZeroIso_hom]
  exact integralH0Augmentation_naturality _

/-- The actual H0 isomorphism on the two connected cover pieces. -/
noncomputable def circleCoverHomologyZeroIso :
    (integralCoverHomology (TopCat.of ↥(sphereNorthComplement 1)) 0 ⊞
      integralCoverHomology (TopCat.of ↥(sphereSouthComplement 1)) 0) ≅
        ModuleCat.of ℤ (ℤ × ℤ) :=
  (biprod.mapIso circleNorthHomologyZeroIso circleSouthHomologyZeroIso).trans
    (ModuleCat.biprodIsoProd (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ))

/-- All actual inclusion-induced H0 maps have the signed-sum normal form.
Only augmentation naturality is needed, so no component labelling is assumed. -/
theorem circleMayerVietorisFirst_normalForm :
    integralMayerVietorisFirst (TopCat.of (EuclideanSphereModel 1))
        (sphereNorthComplement 1) (sphereSouthComplement 1) 0 ≫
      circleCoverHomologyZeroIso.hom =
        circleIntersectionHomologyZeroIso.hom ≫ integralCircleSignedSum := by
  apply (cancel_mono (ModuleCat.biprodIsoProd (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)).inv).1
  simp only [circleCoverHomologyZeroIso, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, biprod.mapIso_hom]
  apply biprod.hom_ext
  · simp only [integralMayerVietorisFirst, Category.assoc, biprod.map_fst,
      biprod.lift_fst_assoc,
      ModuleCat.biprodIsoProd_inv_comp_fst, integralCircleSignedSum_comp_fst,
      circleIntersectionHomologyZeroIso_hom_comp_sum, circleNorthHomologyZeroIso_hom]
    exact integralH0Augmentation_naturality _
  · simp only [integralMayerVietorisFirst, Category.assoc, biprod.map_snd,
      biprod.lift_snd_assoc,
      ModuleCat.biprodIsoProd_inv_comp_snd, integralCircleSignedSum_comp_snd,
      Preadditive.neg_comp, Preadditive.comp_neg,
      circleIntersectionHomologyZeroIso_hom_comp_sum, circleSouthHomologyZeroIso_hom]
    exact congrArg Neg.neg (integralH0Augmentation_naturality _)

/-- The actual connecting map expressed in the actual two integer coordinates. -/
noncomputable def circleIntegralConnectingToPair :
    integralCoverHomology (TopCat.of (EuclideanSphereModel 1)) 1 ⟶
      ModuleCat.of ℤ (ℤ × ℤ) :=
  integralMayerVietorisConnecting (TopCat.of (EuclideanSphereModel 1))
      (sphereNorthComplement 1) (sphereSouthComplement 1)
      (sphereNorthComplement_open 1) (sphereSouthComplement_open 1)
      (spherePoleComplements_cover 1) 1 0 rfl ≫ circleIntersectionHomologyZeroIso.hom

theorem circleIntegralConnectingToPair_mono : Mono circleIntegralConnectingToPair := by
  let : Mono (integralMayerVietorisConnecting (TopCat.of (EuclideanSphereModel 1))
      (sphereNorthComplement 1) (sphereSouthComplement 1)
      (sphereNorthComplement_open 1) (sphereSouthComplement_open 1)
      (spherePoleComplements_cover 1) 1 0 rfl) := circleMayerVietorisConnecting_mono
  unfold circleIntegralConnectingToPair
  infer_instance

theorem circleIntegralConnectingToPair_comp_signedSum :
    circleIntegralConnectingToPair ≫ integralCircleSignedSum = 0 := by
  rw [circleIntegralConnectingToPair, Category.assoc, ←circleMayerVietorisFirst_normalForm,
    ←Category.assoc, integralMayerVietorisConnecting_comp_first, CategoryTheory.Limits.zero_comp]

/-- Actual Mayer–Vietoris exactness, transported by the proved actual H0
isomorphisms and actual inclusion-map normal form. -/
theorem circleIntegralConnectingToPair_exact :
    (ShortComplex.mk circleIntegralConnectingToPair integralCircleSignedSum
      circleIntegralConnectingToPair_comp_signedSum).Exact := by
  let X := TopCat.of (EuclideanSphereModel 1)
  let U := sphereNorthComplement 1
  let V := sphereSouthComplement 1
  let δ := integralMayerVietorisConnecting X U V (sphereNorthComplement_open 1)
    (sphereSouthComplement_open 1) (spherePoleComplements_cover 1) 1 0 rfl
  let S := ShortComplex.mk δ (integralMayerVietorisFirst X U V 0)
    (integralMayerVietorisConnecting_comp_first X U V (sphereNorthComplement_open 1)
      (sphereSouthComplement_open 1) (spherePoleComplements_cover 1) 1 0 rfl)
  let e : S ≅ ShortComplex.mk circleIntegralConnectingToPair integralCircleSignedSum
      circleIntegralConnectingToPair_comp_signedSum :=
    ShortComplex.isoMk (Iso.refl _) circleIntersectionHomologyZeroIso circleCoverHomologyZeroIso
      (by simp only [Iso.refl_hom, Category.id_comp]; rfl)
      circleMayerVietorisFirst_normalForm.symm
  exact ShortComplex.exact_of_iso e
    (integralMayerVietoris_exactAtIntersection X U V (sphereNorthComplement_open 1)
      (sphereSouthComplement_open 1) (spherePoleComplements_cover 1) 1 0 rfl)

/-- The genuine integral singular H1 of the actual ordinary Euclidean circle
is the actual integer module. No circle/sphere homology principle is assumed. -/
noncomputable def circleIntegralHomologyOneIso :
    integralCoverHomology (TopCat.of (EuclideanSphereModel 1)) 1 ≅ ModuleCat.of ℤ ℤ := by
  let : Mono circleIntegralConnectingToPair := circleIntegralConnectingToPair_mono
  exact integralCircleKernelIso circleIntegralConnectingToPair
    circleIntegralConnectingToPair_comp_signedSum circleIntegralConnectingToPair_exact

/-- The isomorphism is the first coordinate of the genuine connecting map
in the proved two-component H0 coordinates. -/
@[simp] theorem circleIntegralHomologyOneIso_hom_apply
    (x : integralCoverHomology (TopCat.of (EuclideanSphereModel 1)) 1) :
    circleIntegralHomologyOneIso.hom x = (circleIntegralConnectingToPair x).1 := rfl

/-- Genuine integral singular H3 of the actual ordinary Euclidean 3-sphere,
using the previously proved actual dimension shift and the proved H1 base. -/
noncomputable def threeSphereIntegralHomologyThreeIso :
    integralCoverHomology (TopCat.of (EuclideanSphereModel 3)) 3 ≅ ModuleCat.of ℤ ℤ :=
  threeSphereThirdHomologyIsoCircleFirst.trans circleIntegralHomologyOneIso

theorem circleIntegralHomologyOne_rank :
    Module.rank ℤ (integralCoverHomology (TopCat.of (EuclideanSphereModel 1)) 1) = 1 :=
  circleIntegralHomologyOneIso.toLinearEquiv.rank_eq.trans (CommSemiring.rank_self ℤ)

theorem circleIntegralHomologyOne_finrank :
    Module.finrank ℤ (integralCoverHomology (TopCat.of (EuclideanSphereModel 1)) 1) = 1 :=
  circleIntegralHomologyOneIso.toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℤ)

theorem threeSphereIntegralHomologyThree_rank :
    Module.rank ℤ (integralCoverHomology (TopCat.of (EuclideanSphereModel 3)) 3) = 1 :=
  threeSphereIntegralHomologyThreeIso.toLinearEquiv.rank_eq.trans (CommSemiring.rank_self ℤ)

theorem threeSphereIntegralHomologyThree_finrank :
    Module.finrank ℤ (integralCoverHomology (TopCat.of (EuclideanSphereModel 3)) 3) = 1 :=
  threeSphereIntegralHomologyThreeIso.toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℤ)

end DaisyRips
