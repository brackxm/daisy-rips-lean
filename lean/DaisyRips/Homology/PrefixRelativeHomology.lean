/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PrefixRetraction
import DaisyRips.Homology.PrefixSphereCounts
import DaisyRips.Homology.AbstractComplexRelativeComparison
import Mathlib.LinearAlgebra.FreeModule.PID

open AlgebraicTopology CategoryTheory CategoryTheory.Limits ContinuousMap Finset HomologicalComplex

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

private def homologySplitMono {P : SSetPair.{0}} (s : SplitMono P.hom) (k : ℕ) :
    SplitMono (SSet.homologyMap P.hom ℤₘ k) where
  retraction := SSet.homologyMap s.retraction ℤₘ k
  id := by rw [← SSet.homologyMap_comp, s.id, SSet.homologyMap_id]

/-- Retraction of a simplicial inclusion splits the integral homology sequence
in each degree, along the actual inclusion and quotient maps. -/
def integralPairHomologySplitting (P : SSetPair.{0}) (s : SplitMono P.hom) (k : ℕ) :
    (ShortComplex.mk _ _ (P.homologyMap_hom_homologyπ ℤₘ k)).Splitting := by
  let t := homologySplitMono s k
  apply ShortComplex.Splitting.ofExactOfRetraction _ (P.homology_exact₂ ℤₘ k) t.retraction t.id
  cases k with
  | zero => infer_instance
  | succ k =>
    let u := homologySplitMono s k
    let : Mono (SSet.homologyMap P.hom ℤₘ k) := mono_of_mono_fac u.id
    have hz : P.homologyδ ℤₘ (k + 1) k rfl = 0 :=
      (cancel_mono (SSet.homologyMap P.hom ℤₘ k)).mp
        ((P.homologyδ_comp ℤₘ (k + 1) k rfl).trans CategoryTheory.Limits.zero_comp.symm)
    exact (ShortComplex.exact_iff_epi (S := ShortComplex.mk _ _
      (P.comp_homologyδ ℤₘ (k + 1) k rfl)) hz).mp (P.homology_exact₃ ℤₘ (k + 1) k rfl)

/-- The singular pair at a filtration step consists of the current stage and
the actual image of the preceding stage. -/
abbrev scaleTwoColexPrefixSingularPair {α : Type} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) : SSetPair.{0} :=
  singularRelativePair (TopCat.of (geometricRealization (scaleTwoRipsComplex (colexPrefix D S))))
    (Set.range (realizationMap (colexPrefixVertexEmbedding D S) (colexPrefixVertexEmbedding_faces D S)))

/-- The preceding stage's singular simplicial subset has an actual retraction. -/
def scaleTwoColexPrefixSingularPairSplitMono {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    SplitMono (scaleTwoColexPrefixSingularPair D S).hom := by
  let X := TopCat.of (geometricRealization (scaleTwoRipsComplex (colexPrefix D S)))
  let Y := geometricRealization (scaleTwoRipsComplex (strictColexPrefix D S))
  let j : C(Y, X) :=
    realizationMap (colexPrefixVertexEmbedding D S) (colexPrefixVertexEmbedding_faces D S)
  let A := Set.range j
  let e : Y ≃ₜ A :=
    abstractComplexRealizedSubspaceHomeomorph (colexPrefixVertexEmbedding D S)
      (colexPrefixVertexEmbedding_faces D S)
  let r := (scaleTwoColexPrefix_hasRetraction hD hS hne).choose
  have hr := (scaleTwoColexPrefix_hasRetraction hD hS hne).choose_spec
  let q : X ⟶ TopCat.of A := TopCat.ofHom ((⟨e, e.continuous⟩ : C(Y, A)).comp r)
  have hq : smallSubsetSpaceInclusion X A ≫ q = 𝟙 _ := by
    apply TopCat.hom_ext
    ext x : 1
    obtain ⟨y, rfl⟩ := e.surjective x
    change e (r (j y)) = e y
    rw [hr y]
  refine ⟨TopCat.toSSet.map q ≫ (singularSubsetIso X A).hom, ?_⟩
  apply (cancel_epi (singularSubsetIso X A).hom).mp
  change (singularSubsetIso X A).hom ≫ (singularSubset X A).ι ≫ TopCat.toSSet.map q ≫
      (singularSubsetIso X A).hom = _
  rw [← Category.assoc (singularSubsetIso X A).hom, show
      (singularSubsetIso X A).hom ≫ (singularSubset X A).ι =
        TopCat.toSSet.map (smallSubsetSpaceInclusion X A) from rfl,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, hq]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  change (singularSubsetIso X A).hom = (singularSubsetIso X A).hom ≫ 𝟙 (singularSubset X A : SSet)
  exact (Category.comp_id _).symm

/-- At each noninitial stage, the inclusion and quotient maps form an actual
split short exact sequence on integral singular homology. -/
def scaleTwoColexPrefixIntegralHomologySplitting {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) (k : ℕ) :
    (ShortComplex.mk _ _ ((scaleTwoColexPrefixSingularPair D S).homologyMap_hom_homologyπ ℤₘ k)).Splitting :=
  integralPairHomologySplitting _ (scaleTwoColexPrefixSingularPairSplitMono hD hS hne) k

/-- Relative integral H₃ of one actual filtration step is free on exactly
the local number of new three-spheres. -/
def scaleTwoColexPrefixRelativeIntegralH3Iso {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} (hD : DownClosed D) (hS : S ∈ D) (hne : S.Nonempty) :
    (scaleTwoColexPrefixSingularPair D S).homology ℤₘ 3 ≅
      ModuleCat.of ℤ (Fin (explicitLocalSphereCount D S) → ℤ) := by
  let P := colexPrefix D S
  let Q := strictColexPrefix D S
  let X := TopCat.of (geometricRealization (scaleTwoRipsComplex P))
  let A := abstractComplexRealizedSubspace (colexPrefixVertexEmbedding D S) (colexPrefixVertexEmbedding_faces D S)
  let J := scaleTwoColexPrefixSingularPair D S
  let p := explicitGlobalSphereCount P
  let q := explicitGlobalSphereCount Q
  let eP : J.right.homology ℤₘ 3 ≅ ModuleCat.of ℤ (Fin p → ℤ) :=
    scaleTwoRipsIntegralH3Iso (colexPrefix_downClosed hD S) ⟨S, hS, le_rfl⟩
  let eQ : J.left.homology ℤₘ 3 ≅ ModuleCat.of ℤ (Fin q → ℤ) :=
    (homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 3).mapIso
      (singularSubsetChainIso ℤₘ X A).symm ≪≫
      integralSingularHomologyIso 3 (abstractComplexRealizedSubspaceHomeomorph
        (colexPrefixVertexEmbedding D S) (colexPrefixVertexEmbedding_faces D S)).symm.toHomotopyEquiv ≪≫
      scaleTwoRipsIntegralH3Iso (strictColexPrefix_downClosed hD S) (strictColexPrefix_nonempty hD hS hne)
  let sp := scaleTwoColexPrefixIntegralHomologySplitting hD hS hne 3
  let M : ModuleCat.{0} ℤ := J.left.homology ℤₘ 3
  let N : ModuleCat.{0} ℤ := J.homology ℤₘ 3
  let T : ModuleCat.{0} ℤ := J.right.homology ℤₘ 3
  let s : N ⟶ T := sp.s
  have hs : Mono s := mono_of_mono_fac sp.s_g
  let intoFree := eP.toLinearEquiv.toLinearMap.comp s.hom
  have hInj : Function.Injective intoFree :=
    eP.toLinearEquiv.injective.comp ((ModuleCat.mono_iff_injective s).mp hs)
  let : Module.Finite ℤ M := Module.Finite.equiv eQ.toLinearEquiv.symm
  let : Module.Free ℤ M := Module.Free.of_equiv eQ.toLinearEquiv.symm
  let : Module.Finite ℤ N := Module.Finite.of_injective intoFree hInj
  let : Module.IsTorsionFree ℤ N := hInj.moduleIsTorsionFree intoFree intoFree.map_smul
  let B := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := N)
  let : Module ℤ ((↑M : Type) × (↑N : Type)) := Prod.instModule
  let eProd : (↑T : Type) ≃ₗ[ℤ] (↑M : Type) × (↑N : Type) :=
    (sp.isoBinaryBiproduct ≪≫ ModuleCat.biprodIsoProd M N).toLinearEquiv.toAddEquiv.toIntLinearEquiv
  have hsum : p = q + B.1 := by
    calc
      p = Module.finrank ℤ T := (eP.toLinearEquiv.finrank_eq.trans (by simp)).symm
      _ = Module.finrank ℤ M + Module.finrank ℤ N :=
        eProd.finrank_eq.trans (Module.finrank_prod (R := ℤ) (M := ↑M) (M' := ↑N))
      _ = q + B.1 := by
        rw [show Module.finrank ℤ (↑M : Type) = q from eQ.toLinearEquiv.finrank_eq.trans (by simp),
          Module.finrank_eq_card_basis B.2]
        simp
  have hcount : p = q + explicitLocalSphereCount D S := explicitGlobalSphereCount_colexPrefix_step hS
  have hB : B.1 = explicitLocalSphereCount D S := by omega
  rw [← hB]
  exact B.2.equivFun.toModuleIso

/-- The same relative group is computed by ordinary simplicial chains of the
actual filtration pair, with the smaller stage's ordering induced from the larger. -/
def scaleTwoColexPrefixRelativeSimplicialH3Iso {α : Type} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α} {n : ℕ} (hD : DownClosed D) (hS : S ∈ D)
    (hne : S.Nonempty) (e : colexPrefix D S ↪ Fin (n + 1)) :
    (abstractComplexSimplicialPair (colexPrefixVertexEmbedding D S)
      (colexPrefixVertexEmbedding_faces D S) e).homology ℤₘ 3 ≅
      ModuleCat.of ℤ (Fin (explicitLocalSphereCount D S) → ℤ) :=
  abstractComplexRelativeSingularHomologyIso (colexPrefixVertexEmbedding D S)
    (colexPrefixVertexEmbedding_faces D S) e 3 ≪≫ scaleTwoColexPrefixRelativeIntegralH3Iso hD hS hne

end
end DaisyRips
