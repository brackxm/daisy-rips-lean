/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplexAcyclic
import DaisyRips.Homology.SingularHomologyBridge
import DaisyRips.Topology.StarConeTopology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open ContinuousMap Convexity
open scoped Simplicial

universe w v u

namespace DaisyRips

/-- An actual edge from the first vertex of the standard simplex to any
of its vertices proves its ordinary simplicial connectedness. -/
noncomputable def simplexFirstVertexEdge (n : ℕ) (x : (Δ[n] : SSet.{w}) _⦋0⦌) :
    (Δ[n] : SSet.{w}).Edge (SSet.stdSimplex.const n 0 _) x :=
  SSet.Edge.ofTruncated
    { edge := SSet.stdSimplex.edge n 0 (SSet.stdSimplex.obj₀Equiv x) (Fin.zero_le _)
      src_eq := by
        apply SSet.stdSimplex.obj₀Equiv.injective
        change ((Δ[n] : SSet.{w}).δ (1 : Fin 2)
          (SSet.stdSimplex.edge n 0 (SSet.stdSimplex.obj₀Equiv x) (Fin.zero_le _))) 0 = 0
        simp [SSet.stdSimplex.δ_apply, SSet.stdSimplex.edge]
      tgt_eq := by
        apply SSet.stdSimplex.obj₀Equiv.injective
        change ((Δ[n] : SSet.{w}).δ (0 : Fin 2)
          (SSet.stdSimplex.edge n 0 (SSet.stdSimplex.obj₀Equiv x) (Fin.zero_le _))) 0 = x 0
        simp [SSet.stdSimplex.δ_apply, SSet.stdSimplex.edge, SSet.stdSimplex.obj₀Equiv] }

theorem simplex_isConnected (n : ℕ) : (Δ[n] : SSet.{w}).IsConnected where
  allEq a b := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact (SSet.π₀.sound (simplexFirstVertexEdge n x)).symm.trans
      (SSet.π₀.sound (simplexFirstVertexEdge n y))

section Coefficients

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The ordinary H0 generator represented by an actual vertex. -/
noncomputable def simplicialH0Generator (X : SSet.{w}) (x : X _⦋0⦌) :
    R ⟶ X.homology R 0 :=
  (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
    (X.chainComplex R).homologyπ 0

theorem simplicialH0Generator_augmentation (X : SSet.{w}) (x : X _⦋0⦌) :
    simplicialH0Generator R X x ≫ X.homology₀ε R = 𝟙 R :=
  by simpa only [simplicialH0Generator, Category.assoc] using
    X.liftCycles_ιChainComplex_homologyπ_homology₀ε R x

theorem simplicialH0Generator_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    simplicialH0Generator R X x ≫ SSet.homologyMap f R 0 =
      simplicialH0Generator R Y (f.app _ x) := by
  unfold simplicialH0Generator
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  simp only [SSet.ι_chainComplexMap_f]

/-- Ordinary H0 maps are determined by actual vertex generators. -/
theorem simplicialH0_hom_ext (X : SSet.{w}) {T : C} {a b : X.homology R 0 ⟶ T}
    (h : ∀ x, simplicialH0Generator R X x ≫ a = simplicialH0Generator R X x ≫ b) : a = b := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  apply (cancel_epi (inv ((X.chainComplex R).iCycles 0))).mp
  apply SSet.chainComplex_hom_ext
  intro x
  have hx : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).mp
    simp
  simpa only [← Category.assoc, hx, simplicialH0Generator] using h x

/-- The genuine ordinary H0 augmentation commutes with actual simplicial
maps. This will identify the degree-zero comparison, rather than assuming it. -/
theorem simplicialH0_augmentation_naturality {X Y : SSet.{w}} (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  apply simplicialH0_hom_ext R X
  intro x
  rw [← Category.assoc, simplicialH0Generator_naturality,
    simplicialH0Generator_augmentation, simplicialH0Generator_augmentation]

end Coefficients

/-- A concrete affine homotopy contracts the actual finite topological
standard simplex to its first vertex. -/
theorem finiteStdSimplex_contractible (n : ℕ) :
    ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) := by
  classical
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨StdSimplex.single 0,
    ⟨simplexSegmentHomotopy (ContinuousMap.id _) (ContinuousMap.const _ (StdSimplex.single 0))⟩⟩

theorem topologicalSimplex_contractible (n : ℕ) :
    ContractibleSpace (SimplexCategory.toTop.{w}.obj ⦋n⦌) := by
  let : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) := finiteStdSimplex_contractible n
  change ContractibleSpace (ULift.{w} (StdSimplex ℝ (Fin (n + 1))))
  exact Homeomorph.ulift.contractibleSpace

section Comparison

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The canonical comparison uses the ACTUAL unit of realization/singular
adjunction and the library's topological-simplex identification. -/
noncomputable def simplexSingularComparison (n : ℕ) :
    (Δ[n] : SSet.{w}).chainComplex R ⟶
      (((singularChainComplexFunctor C).obj R).obj (SimplexCategory.toTop.{w}.obj ⦋n⦌)) :=
  SSet.chainComplexMap (SSet.stdSimplexToTop.app ⦋n⦌) R

/-- The actual canonical comparison is a quasi-isomorphism for each standard
simplex. Higher degrees use two proved contractions; degree zero uses the
proved naturality of the actual H0 augmentation. -/
theorem simplexSingularComparison_quasiIso (n : ℕ) :
    QuasiIso (simplexSingularComparison R n) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hk : k = 0
  · subst k
    let : (Δ[n] : SSet.{w}).IsConnected := simplex_isConnected n
    let Y := TopCat.toSSet.obj (SimplexCategory.toTop.{w}.obj ⦋n⦌)
    let ε := Y.homology₀ε R
    let h := HomologicalComplex.homologyMap (simplexSingularComparison R n) 0
    have hε : IsIso ε := by
      change IsIso ((SimplexCategory.toTop.{w}.obj ⦋n⦌).singularHomology₀ε R)
      infer_instance
    have he : h ≫ ε = (Δ[n] : SSet.{w}).homology₀ε R :=
      simplicialH0_augmentation_naturality R (SSet.stdSimplexToTop.app ⦋n⦌)
    have hh : IsIso (h ≫ ε) := by rw [he]; infer_instance
    exact @IsIso.of_isIso_comp_right C _ _ _ _ h ε hε hh
  · let : ContractibleSpace (SimplexCategory.toTop.{w}.obj ⦋n⦌) :=
      topologicalSimplex_contractible n
    exact (simplexHomology_isZero R n k hk).isIso
      (isZero_singularHomology_of_contractible R k (SimplexCategory.toTop.{w}.obj ⦋n⦌) hk)
      (HomologicalComplex.homologyMap (simplexSingularComparison R n) k)

noncomputable def simplexSingularComparisonHomologyIso (n k : ℕ) :
    (Δ[n] : SSet.{w}).homology R k ≅
      (((singularHomologyFunctor C k).obj R).obj (SimplexCategory.toTop.{w}.obj ⦋n⦌)) := by
  change ((Δ[n] : SSet.{w}).chainComplex R).homology k ≅
    ((((singularChainComplexFunctor C).obj R).obj (SimplexCategory.toTop.{w}.obj ⦋n⦌))).homology k
  letI := simplexSingularComparison_quasiIso R n
  letI : IsIso (HomologicalComplex.homologyMap (simplexSingularComparison R n) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  exact asIso (HomologicalComplex.homologyMap (simplexSingularComparison R n) k)

/-- The canonical comparison exists for every simplicial set, with no
quasi-isomorphism assertion built into its definition. -/
noncomputable def realizationSingularComparison (X : SSet.{w}) :
    X.chainComplex R ⟶ (((singularChainComplexFunctor C).obj R).obj (SSet.toTop.obj X)) :=
  SSet.chainComplexMap (sSetTopAdj.unit.app X) R

theorem realizationSingularComparison_naturality {X Y : SSet.{w}} (f : X ⟶ Y) :
    SSet.chainComplexMap f R ≫ realizationSingularComparison R Y =
      realizationSingularComparison R X ≫
        ((singularChainComplexFunctor C).obj R).map (SSet.toTop.map f) := by
  change ((SSet.chainComplexFunctor C).obj R).map f ≫
      ((SSet.chainComplexFunctor C).obj R).map (sSetTopAdj.unit.app Y) =
    ((SSet.chainComplexFunctor C).obj R).map (sSetTopAdj.unit.app X) ≫
      ((SSet.chainComplexFunctor C).obj R).map (TopCat.toSSet.map (SSet.toTop.map f))
  have h := ((SSet.chainComplexFunctor C).obj R).congr_map (sSetTopAdj.unit.naturality f)
  simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.id_map,
    CategoryTheory.Functor.comp_map] using h

/-- On a standard simplex, the genuine realization comparison followed by
the genuine topological-simplex isomorphism is the comparison already proved. -/
theorem realizationSimplexComparison_factor (n : ℕ) :
    realizationSingularComparison R (Δ[n] : SSet.{w}) ≫
      ((singularChainComplexFunctor C).obj R).map (SSet.toTopSimplex.hom.app ⦋n⦌) =
        simplexSingularComparison R n := by
  change SSet.chainComplexMap (sSetTopAdj.unit.app (Δ[n] : SSet.{w})) R ≫
    SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTopSimplex.hom.app ⦋n⦌)) R = _
  rw [← CategoryTheory.Functor.map_comp]
  congr 1

/-- The canonical unit comparison is a quasi-isomorphism on each standard simplex. -/
theorem realizationSimplexComparison_quasiIso (n : ℕ) :
    QuasiIso (realizationSingularComparison R (Δ[n] : SSet.{w})) := by
  rw [← quasiIso_iff_comp_right (realizationSingularComparison R (Δ[n] : SSet.{w}))
    (((singularChainComplexFunctor C).obj R).map (SSet.toTopSimplex.hom.app ⦋n⦌))]
  rw [realizationSimplexComparison_factor]
  exact simplexSingularComparison_quasiIso R n

/-- An actual all-degree homology isomorphism induced by the actual unit
comparison on the genuine realization of a standard simplex. -/
noncomputable def realizationSimplexComparisonHomologyIso (n k : ℕ) :
    (Δ[n] : SSet.{w}).homology R k ≅
      (((singularHomologyFunctor C k).obj R).obj (SSet.toTop.obj (Δ[n] : SSet.{w}))) := by
  change ((Δ[n] : SSet.{w}).chainComplex R).homology k ≅
    ((((singularChainComplexFunctor C).obj R).obj (SSet.toTop.obj (Δ[n] : SSet.{w})))).homology k
  letI := realizationSimplexComparison_quasiIso R n
  letI : IsIso (HomologicalComplex.homologyMap
      (realizationSingularComparison R (Δ[n] : SSet.{w})) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  exact asIso (HomologicalComplex.homologyMap (realizationSingularComparison R (Δ[n] : SSet.{w})) k)

end Comparison

end DaisyRips
