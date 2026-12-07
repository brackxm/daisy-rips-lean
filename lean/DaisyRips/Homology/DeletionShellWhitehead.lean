/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ScaleThreeCube
import DaisyRips.Homology.BouquetHomologyVanishing
import DaisyRips.Homology.HurewiczInjectivity
import DaisyRips.Topology.SphereBouquetConnectivity
import Mathlib.LinearAlgebra.FreeModule.PID

open CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Classical

namespace DaisyRips

noncomputable section

private theorem scaleThreeTrimmedDeletionShell_compact (A : Finset (Fin n)) :
    CompactSpace (ScaleThreeTrimmedDeletionShell A) :=
  realizationOnFaces_compactSpace _ _ (fun {_ _} _ h hs _ => scaleThreeTrimmedDeletionShell_lower A h hs)

/-- The trimmed shell is simply connected because the reattachment splitting
makes it a retract of a simply connected wedge model of the original shell. -/
theorem scaleThreeLinkDeletionShell_trim_simplyConnected (A : Finset (Fin n)) (hA : A.Nonempty) :
    SimplyConnectedSpace (ScaleThreeTrimmedDeletionShell A) := by
  let X := ScaleThreeTrimmedDeletionShell A
  let : CompactSpace X := scaleThreeTrimmedDeletionShell_compact A
  obtain ⟨p, ⟨e⟩⟩ := scaleThreeLinkDeletionShell_trim_reattach A hA
  obtain ⟨b⟩ := scaleThreeLinkDeletionShell_bouquet A hA
  let q := sphereBouquetBasepoint 6 (A.card.choose 4)
  let : SimplyConnectedSpace (SphereBouquet 6 (A.card.choose 4)) :=
    sphereBouquet_simplyConnected 6 _ (by decide)
  let : SimplyConnectedSpace (PointedWedge p q) :=
    (e.symm.trans b).simplyConnectedSpace
  let i := pointedWedgeLeft p q
  let r := pointedWedgeProjectionLeft p q
  have hr : r.comp i = ContinuousMap.id X := rfl
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨?_, fun {x y} u v => ?_⟩
  · have hs : Function.Surjective r := fun x => ⟨i x, congrFun (congrArg DFunLike.coe hr) x⟩
    exact hs.pathConnectedSpace r.continuous
  · have hmap (z : Path x y) : (z.map i.continuous).map r.continuous = z := by
      ext t
      rfl
    have h := (SimplyConnectedSpace.paths_homotopic (u.map i.continuous) (v.map i.continuous)).map r
    change @Path.Homotopic X _ x y ((u.map i.continuous).map r.continuous)
      ((v.map i.continuous).map r.continuous) at h
    rwa [hmap u, hmap v] at h

/-- All six-dimensional rank of the untrimmed shell is accounted for by the
reattached spheres. In other positive degrees the untrimmed shell is acyclic. -/
theorem scaleThreeLinkDeletionShell_trim_integralHomology_isZero
    (A : Finset (Fin n)) (hA : A.Nonempty) (k : ℕ) (hk : k ≠ 0) :
    IsZero (integralSingularHomology k (ScaleThreeTrimmedDeletionShell A)) := by
  let X := ScaleThreeTrimmedDeletionShell A
  let M := integralSingularHomology k X
  let c := A.card.choose 4
  let q := sphereBouquetBasepoint 6 c
  let : CompactSpace X := scaleThreeTrimmedDeletionShell_compact A
  obtain ⟨p, ⟨e⟩⟩ := scaleThreeLinkDeletionShell_trim_reattach A hA
  obtain ⟨b⟩ := scaleThreeLinkDeletionShell_bouquet A hA
  let B := integralSingularHomology k (SphereBouquet 6 c)
  let split : B ≅ M ⊞ B :=
    integralSingularHomologyIso k (b.symm.trans e) ≪≫
      pointedWedgeIntegralPositiveHomologyAdditivityIso p q
        (realizationOnFaces_pointedOpenContraction _ _
          (fun {_ _} _ h hs _ => scaleThreeTrimmedDeletionShell_lower A h hs) p)
        (sphereBouquetPointedOpenContraction 6 c) k hk
  by_cases h6 : k = 6
  · subst k
    let C := ModuleCat.of ℤ (Fin c → ℤ)
    let eC : integralSingularHomology 6 (SphereBouquet 6 c) ≅ C :=
      sphereBouquetIntegralHomologyIsoOfSphere 6 6 (by decide) (simplexSphereOrientationIso 4).symm c
    let eB : C ≅ integralSingularHomology 6 X ⊞ C :=
      eC.symm ≪≫ split ≪≫ biprod.mapIso (Iso.refl _) eC
    let N := integralSingularHomology 6 X
    let j : N ⟶ C := biprod.inl ≫ eB.inv
    have hj : Function.Injective j.hom :=
      (ModuleCat.mono_iff_injective j).mp (inferInstanceAs (Mono (biprod.inl ≫ eB.inv)))
    let : Module.Finite ℤ N := Module.Finite.of_injective j.hom hj
    let : Module.IsTorsionFree ℤ N := hj.moduleIsTorsionFree j.hom j.hom.map_smul
    let : Module ℤ ((↑N : Type) × (Fin c → ℤ)) := Prod.instModule
    let eProd : (Fin c → ℤ) ≃ₗ[ℤ] (↑N : Type) × (Fin c → ℤ) :=
      (eB ≪≫ ModuleCat.biprodIsoProd N C).toLinearEquiv.toAddEquiv.toIntLinearEquiv
    have he := eProd.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at he
    have h0 : Module.finrank ℤ N = 0 := by omega
    let : Subsingleton N := (Module.finrank_zero_iff (R := ℤ)).mp h0
    exact ModuleCat.isZero_of_subsingleton N
  · have hz := sphereBouquetIntegralPositiveHomology_isZero 6 c k hk h6
    exact ((biprod_isZero_iff _ _).mp (hz.of_iso split.symm)).1

/-- The deletion-shell proof via closed-ball nullhomotopies, sphere reattachment,
and homology Whitehead. -/
theorem scaleThreeLinkDeletionShell_trim_contractible_of_whitehead
    (A : Finset (Fin n)) (hA : A.Nonempty) : ContractibleSpace (ScaleThreeTrimmedDeletionShell A) := by
  let e := scaleThreeTrimmedDeletionShell_homeomorph A
  let : SimplyConnectedSpace (ScaleThreeTrimmedDeletionShell A) :=
    scaleThreeLinkDeletionShell_trim_simplyConnected A hA
  let : SimplyConnectedSpace (geometricRealization _) :=
    e.toHomotopyEquiv.simplyConnectedSpace
  have h := finiteRealization_contractible_of_acyclic _
    (fun k hk => (scaleThreeLinkDeletionShell_trim_integralHomology_isZero A hA k (by omega)).of_iso
      (integralSingularHomologyIso k e.toHomotopyEquiv))
  let := h
  exact e.symm.contractibleSpace

end

end DaisyRips
