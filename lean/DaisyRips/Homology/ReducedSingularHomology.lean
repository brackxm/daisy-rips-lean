/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BouquetHomologyModels
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Homology.SingleHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical

namespace DaisyRips

noncomputable section

universe w v u

section Augmentation

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The simplicial chain augmentation sends each vertex generator to the
coefficient object in degree zero. -/
def simplicialChainsAugmentation (X : SSet.{w}) :
    X.chainComplex R ⟶ (ChainComplex.single₀ C).obj R :=
  (ChainComplex.toSingle₀Equiv (X.chainComplex R) R).symm
    ⟨SSet.π₀.fromChainComplexXZero X R ≫ Sigma.desc (fun _ => 𝟙 R), by
      rw [← Category.assoc, SSet.π₀.d_fromChainComplexXZero, zero_comp]⟩

@[reassoc (attr := simp)]
theorem simplicialChainsAugmentation_generator (X : SSet.{w}) (x : X _⦋0⦌) :
    X.ιChainComplex x ≫ (simplicialChainsAugmentation R X).f 0 = 𝟙 R := by
  simp [simplicialChainsAugmentation]

theorem simplicialChainsAugmentation_natural {X Y : SSet.{w}} (f : X ⟶ Y) :
    SSet.chainComplexMap f R ≫ simplicialChainsAugmentation R Y = simplicialChainsAugmentation R X := by
  apply HomologicalComplex.to_single_hom_ext
  apply SSet.chainComplex_hom_ext
  intro x
  rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
  exact (simplicialChainsAugmentation_generator R Y (f.app _ x)).trans
    (simplicialChainsAugmentation_generator R X x).symm

private theorem simplicialChainsAugmentation_epi (X : SSet.{w}) (x : X _⦋0⦌) :
    Epi (simplicialChainsAugmentation R X) := by
  let s := (ChainComplex.fromSingle₀Equiv (X.chainComplex R) R).symm (X.ιChainComplex x)
  have hs : s ≫ simplicialChainsAugmentation R X = 𝟙 _ := by
    apply HomologicalComplex.to_single_hom_ext
    rw [HomologicalComplex.comp_f, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
      HomologicalComplex.id_f]
    exact simplicialChainsAugmentation_generator R X x
  exact epi_of_epi_fac hs

/-- Reduced simplicial chains are the kernel of the actual augmentation. -/
abbrev reducedSimplicialChains (X : SSet.{w}) : ChainComplex C ℕ := kernel (simplicialChainsAugmentation R X)

/-- The canonical inclusion of reduced into ordinary chains. -/
abbrev reducedSimplicialChainsInclusion (X : SSet.{w}) : reducedSimplicialChains R X ⟶ X.chainComplex R :=
  kernel.ι (simplicialChainsAugmentation R X)

private theorem simplicialAugmentation_shortExact (X : SSet.{w}) (x : X _⦋0⦌) :
    (ShortComplex.kernelSequence (simplicialChainsAugmentation R X)).ShortExact := by
  refine
    { exact := ShortComplex.kernelSequence_exact _
      mono_f := inferInstance
      epi_g := ?_ }
  exact simplicialChainsAugmentation_epi R X x

/-- At every positive degree, the inclusion from the augmentation kernel
induces the ordinary homology isomorphism. -/
def reducedSimplicialHomologyPositiveIso (X : SSet.{w}) (x : X _⦋0⦌) (n : ℕ) (hn : 0 < n) :
    (reducedSimplicialChains R X).homology n ≅ X.homology R n := by
  let S := ShortComplex.kernelSequence (simplicialChainsAugmentation R X)
  have hS := simplicialAugmentation_shortExact R X x
  let f := homologyMap S.f n
  have hnext : IsZero (S.X₃.homology (n+1)) :=
    isZero_single_obj_homology (ComplexShape.down ℕ) 0 R (n+1) (by omega)
  have hnow : IsZero (S.X₃.homology n) :=
    isZero_single_obj_homology (ComplexShape.down ℕ) 0 R n (by omega)
  have : Mono f := (hS.homology_exact₁ (n+1) n (by simp)).mono_g (hnext.eq_of_src _ 0)
  have : Epi f := (hS.homology_exact₂ n).epi_f (hnow.eq_of_tgt _ 0)
  have hf : IsIso f := isIso_of_mono_of_epi f
  exact @asIso _ _ _ _ f hf

@[simp]
theorem reducedSimplicialHomologyPositiveIso_hom (X : SSet.{w}) (x : X _⦋0⦌) (n : ℕ) (hn : 0 < n) :
    (reducedSimplicialHomologyPositiveIso R X x n hn).hom =
      homologyMap (reducedSimplicialChainsInclusion R X) n := rfl

end Augmentation

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- Actual integral reduced singular homology, formed from the augmentation
kernel of the singular simplicial set. -/
abbrev integralReducedSingularHomology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  (reducedSimplicialChains ℤₘ (TopCat.toSSet.obj (TopCat.of X))).homology n

/-- The canonical reduced-to-ordinary comparison for a nonempty space
in any positive degree. -/
def integralReducedSingularHomologyPositiveIso (n : ℕ) (hn : 0 < n)
    {X : Type} [TopologicalSpace X] (x : X) :
    integralReducedSingularHomology n X ≅ integralSingularHomology n X :=
  reducedSimplicialHomologyPositiveIso ℤₘ _ (TopCat.toSSetObj₀Equiv.symm x) n hn

/-- For a connected chordal graph with an edge, reduced H₂ of its
line-graph clique complex has Euler count `t - e + v - 1`. -/
theorem chordalLineCliqueReducedIntegralH2_finrank_eq_graphTwoEuler
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc : G.Connected) (hch : IsChordal G) (he : G.edgeSet.Nonempty) :
    (Module.finrank ℤ (integralReducedSingularHomology 2
      (geometricRealization (cliqueComplex G.lineGraph))) : ℤ) = graphTwoEuler G := by
  obtain ⟨e⟩ := chordalLineGraph_countedSphereModel G hc hch he
  let x := e.symm (sphereBouquetBasepoint 2 (graphTwoSphereCount G))
  let i := integralReducedSingularHomologyPositiveIso 2 (by decide) x ≪≫
    integralSingularHomologyIso 2 e ≪≫ sphereBouquetTwoIntegralH2Iso (graphTwoSphereCount G)
  have hf : Module.finrank ℤ (integralReducedSingularHomology 2
      (geometricRealization (cliqueComplex G.lineGraph))) = graphTwoSphereCount G :=
    i.toLinearEquiv.finrank_eq.trans (by simp)
  rw [hf, graphTwoSphereCount, Int.toNat_of_nonneg (connectedChordal_graphTwoEuler_nonneg G hc hch)]

/-- The reduced H₂ of the actual auxiliary line-graph clique complex is
free on `explicitLocalSphereCount D S` generators. -/
def auxLineCliqueReducedIntegralH2Iso {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    integralReducedSingularHomology 2 (geometricRealization (auxLineCliqueComplex D S)) ≅
      ModuleCat.of ℤ (Fin (explicitLocalSphereCount D S) → ℤ) := by
  let e := realizationHomeomorphOfIso (lineGraphCliqueComplexIsoEarlierLink hD hS)
  let x := e.symm ((earlierLink_countedSphereModel hD hS hne).some.symm
    (sphereBouquetBasepoint 2 (explicitLocalSphereCount D S)))
  exact integralReducedSingularHomologyPositiveIso 2 (by decide) x ≪≫
    integralSingularHomologyIso 2 e.toHomotopyEquiv ≪≫ earlierLinkIntegralH2Iso hD hS hne

theorem auxLineCliqueReducedIntegralH2_rank {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    Module.rank ℤ (integralReducedSingularHomology 2 (geometricRealization (auxLineCliqueComplex D S))) =
      explicitLocalSphereCount D S :=
  (auxLineCliqueReducedIntegralH2Iso hD hS hne).toLinearEquiv.rank_eq.trans (by simp)

theorem auxLineCliqueReducedIntegralH2_finrank {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    Module.finrank ℤ (integralReducedSingularHomology 2 (geometricRealization (auxLineCliqueComplex D S))) =
      explicitLocalSphereCount D S :=
  (auxLineCliqueReducedIntegralH2Iso hD hS hne).toLinearEquiv.finrank_eq.trans (by simp)

/-- The global sphere count is the sum of the actual local reduced H₂ Betti
numbers over the nonempty faces. -/
theorem explicitGlobalSphereCount_eq_sum_auxLineReducedH2 {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) :
    explicitGlobalSphereCount D = ∑ S ∈ D.toFinset.erase ∅,
      Module.finrank ℤ (integralReducedSingularHomology 2 (geometricRealization (auxLineCliqueComplex D S))) := by
  rw [explicitGlobalSphereCount]
  calc
    _ = ∑ S ∈ D.toFinset.erase ∅, explicitLocalSphereCount D S := by
      symm
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro S hS hn
      have he : S = ∅ := by simpa only [Finset.mem_erase, hS, and_true, not_not] using hn
      simp [he]
    _ = _ := Finset.sum_congr rfl fun S hS =>
      (auxLineCliqueReducedIntegralH2_finrank hD (Set.mem_toFinset.mp (Finset.mem_erase.mp hS).2)
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)).symm

/-- The global ordinary integral third Betti number is the sum of the local
reduced second Betti numbers. -/
theorem scaleTwoRipsIntegralH3_finrank_eq_sum_auxLineReducedH2 {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex D))) =
      ∑ S ∈ D.toFinset.erase ∅, Module.finrank ℤ
        (integralReducedSingularHomology 2 (geometricRealization (auxLineCliqueComplex D S))) :=
  (scaleTwoRipsIntegralH3_finrank hD hne).trans (explicitGlobalSphereCount_eq_sum_auxLineReducedH2 hD)

end
end DaisyRips
