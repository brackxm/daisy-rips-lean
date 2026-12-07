/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplexBoundarySum
import DaisyRips.Homology.SimplexSphereOrientation
import DaisyRips.Homology.BoundaryNormalizedChains

open CategoryTheory CategoryTheory.Limits Opposite ContinuousMap Convexity
open DaisyRips.CubicalBoundaryMap
open scoped Classical Simplicial unitInterval Topology.Homotopy BigOperators

namespace DaisyRips

noncomputable section

variable {X : Type} [TopologicalSpace X]

private abbrev SS (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)

private abbrev singPoint (x : X) : SS X _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x

private abbrev red (n : ℕ) (x : X) := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex (singPoint x)) n

private abbrev coordMap {n : ℕ} (a : SS X _⦋n⦌) :
    C(StdSimplex ℝ (Fin (n + 1)), X) :=
  (TopCat.of X).toSSetObjEquiv _ a

private theorem mem_singPoint_iff {n : ℕ} {a : SS X _⦋n⦌} (x : X) :
    a ∈ (SSet.Subcomplex.ofSimplex (singPoint x)).obj (op ⦋n⦌) ↔
      coordMap a = ContinuousMap.const _ x := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  let f : ⦋n⦌ ⟶ ⦋0⦌ := ⦋n⦌.const ⦋0⦌ 0
  have hf (u : ⦋n⦌ ⟶ ⦋0⦌) :
      coordMap ((SS X).map u.op (singPoint x)) = ContinuousMap.const _ x := by
    ext z
    exact TopCat.toSSetObjEquiv_naturality_apply u (singPoint x) z
  exact ⟨fun ⟨u, hu⟩ => hu ▸ hf u, fun h =>
    ⟨f, ((TopCat.of X).toSSetObjEquiv _).injective ((hf f).trans h.symm)⟩⟩

private theorem coordMap_face {n : ℕ} (a : SS X _⦋n + 1⦌) (i : Fin (n + 2)) :
    coordMap ((SS X).δ i a) = (coordMap a).comp (simplexCoordinateFaceMap i) := by
  ext z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) a i z

private theorem red_coordMap_constant {q n : ℕ} (hn : n < q) {x : X} (a : (red q x : SSet) _⦋n⦌) :
    coordMap a.val = ContinuousMap.const _ x := by
  apply (mem_singPoint_iff x).mp
  have he := reducedSimplicialSubcomplex_obj_eq (SSet.Subcomplex.ofSimplex (singPoint x)) hn
  exact (Set.ext_iff.mp he a.val).mp a.prop

private theorem red_coordMap_on_boundary {n : ℕ} {x : X} (a : (red (n + 1) x : SSet) _⦋n + 1⦌) :
    ∀ z ∈ simplexCoordinateBoundary (n + 1), coordMap a.val z = x := by
  intro z hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨w, rfl⟩ := exists_simplexCoordinateFaceMap_eq i hi
  have he := red_coordMap_constant (Nat.lt_succ_self n) ((red (n + 1) x : SSet).δ i a)
  exact (ContinuousMap.congr_fun (coordMap_face a.val i) w).symm.trans
    (ContinuousMap.congr_fun he w)

private theorem red_coordMap_on_double_face {n : ℕ} {x : X} (a : (red (n + 1) x : SSet) _⦋n + 2⦌) :
    ∀ z (i j : Fin (n + 3)), i ≠ j → z.weights i = 0 → z.weights j = 0 → coordMap a.val z = x := by
  intro z i j hij hi hj
  obtain ⟨w, rfl⟩ := exists_simplexCoordinateFaceMap_eq i hi
  have he := red_coordMap_on_boundary ((red (n + 1) x : SSet).δ i a) w
  have hw : w ∈ simplexCoordinateBoundary (n + 1) := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    exact ⟨k, by simpa only [simplexCoordinateFaceMap_weight] using hj⟩
  exact (ContinuousMap.congr_fun (coordMap_face a.val i) w).symm.trans (he hw)

private theorem red_mem_of_coordMap_on_boundary {n : ℕ} {x : X} {a : SS X _⦋n⦌}
    (h : ∀ z ∈ simplexCoordinateBoundary n, coordMap a z = x) :
    a ∈ (red n x).obj (op ⦋n⦌) := by
  intro k hk u
  apply (mem_singPoint_iff x).mpr
  ext z
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  apply h
  have hu : ¬ Function.Surjective (u.toOrderHom : Fin (k + 1) → Fin (n + 1)) := by
    intro he
    have := Fintype.card_le_of_surjective _ he
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Surjective at hu
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  exact ⟨i, Finsupp.mapDomain_of_notMem_range z.weights i (fun ⟨j, hj⟩ => hi j hj)⟩

private def redLoop {n : ℕ} {x : X} (a : (red (n + 1) x : SSet) _⦋n + 1⦌) :
    GenLoop (Fin (n + 1)) X x :=
  simplexCubeLoop _ (coordMap a.val) (red_coordMap_on_boundary a)

private theorem redLoop_degenerate {n : ℕ} {x : X} (a : (red (n + 1) x : SSet) _⦋n + 1⦌)
    (ha : a ∈ (red (n + 1) x : SSet).degenerate (n + 1)) : redLoop a = GenLoop.const := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at ha
  obtain ⟨i, b, rfl⟩ := ha
  ext z
  change coordMap ((SS X).σ i b.val) (cubeToSimplex _ z) = x
  exact (TopCat.toSSetObjEquiv_σ_apply (X := TopCat.of X) b.val i (cubeToSimplex _ z)).trans
    (ContinuousMap.congr_fun (red_coordMap_constant (Nat.lt_succ_self n) b) _)

private theorem redLoop_face {n : ℕ} {x : X} (a : (red (n + 1) x : SSet) _⦋n + 2⦌)
    (i : Fin (n + 3)) :
    redLoop ((red (n + 1) x : SSet).δ i a) =
      simplexFaceCubeLoop (coordMap a.val) (red_coordMap_on_double_face a) i := by
  ext z
  change coordMap ((SS X).δ i a.val) (cubeToSimplex _ z) =
    coordMap a.val (simplexCoordinateFaceMap i (cubeToSimplex _ z))
  rw [coordMap_face]
  rfl

private abbrev IntModule := ModuleCat.of ℤ ℤ

variable (n : ℕ) (x : X)

private abbrev piModule [Nontrivial (Fin (n + 1))] :=
  ModuleCat.of ℤ (Additive (HomotopyGroup.Pi (n + 1) X x))

variable [Nontrivial (Fin (n + 1))]

private def loopClassHom (a : (red (n + 1) x : SSet) _⦋n + 1⦌) :
    IntModule ⟶ piModule n x :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (loopClass (redLoop a)))

private def redChainToPi :
    ((red (n + 1) x : SSet).normalizedChainComplex IntModule).X (n + 1) ⟶ piModule n x :=
  normalizedChainsDesc (red (n + 1) x : SSet) IntModule (n + 1)
    (fun a => loopClassHom n x a.val)

private theorem redChainToPi_ι (a : (red (n + 1) x : SSet) _⦋n + 1⦌) :
    (red (n + 1) x : SSet).ιNormalizedChainComplex a ≫ redChainToPi n x = loopClassHom n x a := by
  by_cases ha : a ∈ (red (n + 1) x : SSet).nonDegenerate (n + 1)
  · exact normalizedChainsDesc_ι _ _ _ _ ⟨a, ha⟩
  · have hd := (SSet.mem_degenerate_iff_notMem_nonDegenerate _ a).mpr ha
    rw [SSet.ιNormalizedChainComplex_eq_zero _ _ hd, Limits.zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change 0 = (LinearMap.toSpanSingleton ℤ _ (loopClass (redLoop a))) 1
    rw [LinearMap.toSpanSingleton_apply_one, redLoop_degenerate a hd]
    exact (congrArg (Additive.ofMul : HomotopyGroup.Pi (n + 1) X x → _)
      HomotopyGroup.one_def)

private theorem redChainToPi_d :
    ((red (n + 1) x : SSet).normalizedChainComplex IntModule).d (n + 2) (n + 1) ≫
      redChainToPi n x = 0 := by
  apply SSet.normalizedChainComplex_hom_ext
  intro a _
  rw [← Category.assoc, SSet.ιNormalizedChainComplex_d, Limits.comp_zero, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, redChainToPi_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have he := simplexFaceCubeLoop_alternating_sum (coordMap a.val) (red_coordMap_on_double_face a)
    (by have := Fin.nontrivial_iff_two_le.mp ‹Nontrivial (Fin (n + 1))›; omega)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply, loopClassHom, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply_one]
  rw [← he]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun u => (-1 : ℤ) ^ i.val • loopClass u)
    (redLoop_face a i)

private theorem redLoop_class_eq_zero_of_boundary (a : (red (n + 1) x : SSet) _⦋n + 1⦌)
    (c : ((red (n + 1) x : SSet).normalizedChainComplex IntModule).X (n + 2))
    (hc : ((red (n + 1) x : SSet).normalizedChainComplex IntModule).d (n + 2) (n + 1) c =
      (red (n + 1) x : SSet).ιNormalizedChainComplex (R := IntModule) a 1) :
    loopClass (redLoop a) = 0 := by
  have he := ConcreteCategory.congr_hom (redChainToPi_ι n x a) (1 : ℤ)
  change redChainToPi n x ((red (n + 1) x : SSet).ιNormalizedChainComplex (R := IntModule) a 1) =
    (LinearMap.toSpanSingleton ℤ _ (loopClass (redLoop a))) 1 at he
  rw [LinearMap.toSpanSingleton_apply_one, ← hc] at he
  exact he.symm.trans (ConcreteCategory.congr_hom (redChainToPi_d n x) c)

private theorem simplexCubeLoop_sphereMap (d : ℕ) (f : C(EuclideanSphereModel (d + 2), X))
    (hf : f (euclideanSphereBasepoint (d + 2)) = x) :
    simplexCubeLoop (d + 2) (f.comp (simplexBoundarySphere (d + 1)))
      (fun _ hz => (congrArg f (simplexBoundarySphere_on_boundary _ hz)).trans hf) =
        sphereMapCubeLoop (f.comp ⟨cubeToSimplexSphere (d + 1), (cubeToSimplexSphere (d + 1)).continuous⟩)
          ((congrArg f (cubeToSimplexSphere_basepoint _)).trans hf) := by
  ext z
  exact congrArg f (cubeToSimplexSphere_apply (d + 1) z).symm

set_option maxHeartbeats 600000 in
/-- First-nonzero-degree Hurewicz injectivity for a path-connected space,
in positive degrees at least two, with any integral sphere orientation. -/
theorem sphericalHurewicz_injective [PathConnectedSpace X] (d : ℕ)
    (e : ModuleCat.of ℤ ℤ ≅ integralSingularHomology (d + 2) (EuclideanSphereModel (d + 2)))
    (hπ : ∀ k : ℕ, 0 < k → k < d + 2 → Subsingleton (HomotopyGroup.Pi k X x)) :
    Function.Injective (sphericalHurewicz (Nat.zero_lt_succ (d + 1)) x (e.hom 1)) := by
  let m := sphericalHurewiczHom (by omega : 2 ≤ d + 2) x (e.hom 1)
  apply (injective_iff_map_eq_one m).mpr
  intro u hu
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  let G := cubeLoopSphereMap (by omega : 0 < d + 2) a
  let E := cubeToSimplexSphere (d + 1)
  let f := G.comp ⟨E.symm, E.symm.continuous⟩
  have hEf : E.symm (euclideanSphereBasepoint (d + 2)) = euclideanSphereBasepoint (d + 2) :=
    E.symm_apply_eq.mpr (cubeToSimplexSphere_basepoint (d + 1)).symm
  have hf : f (euclideanSphereBasepoint (d + 2)) = x :=
    (congrArg G hEf).trans (cubeLoopSphereMap_apply_basepoint _ a)
  have hG : integralSingularHomologyMap (d + 2) G = 0 := by
    apply (cancel_epi e.hom).mp
    rw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact congrArg Multiplicative.toAdd hu
  have hzero : integralSingularHomologyMap (d + 2) f
      ((simplexSphereOrientationIso d).hom 1) = 0 := by
    unfold f
    rw [integralSingularHomologyMap_comp, hG, Limits.comp_zero]
    rfl
  let aSimplex := singularSimplexOfSphereMap d f
  have hσ : coordMap aSimplex = f.comp (simplexBoundarySphere (d + 1)) :=
    ((TopCat.of X).toSSetObjEquiv _).apply_symm_apply _
  have hσb : ∀ z ∈ simplexCoordinateBoundary (d + 2), coordMap aSimplex z = x := by
    intro z hz
    rw [hσ]
    exact (congrArg f (simplexBoundarySphere_on_boundary (d + 1) hz)).trans hf
  let b : (red (d + 2) x : SSet) _⦋d + 2⦌ := ⟨aSimplex, red_mem_of_coordMap_on_boundary hσb⟩
  have hb : redLoop b = a := by
    have hloop : redLoop b =
        simplexCubeLoop (d + 2) (f.comp (simplexBoundarySphere (d + 1)))
          (fun _ hz => (congrArg f (simplexBoundarySphere_on_boundary _ hz)).trans hf) :=
      GenLoop.ext _ _ fun z => ContinuousMap.congr_fun hσ (cubeToSimplex _ z)
    rw [hloop, simplexCubeLoop_sphereMap (x := x) d f hf]
    ext z
    change G (E.symm (E (cubeBoundarySphere (d + 2) z))) = a z
    rw [Homeomorph.symm_apply_apply, cubeLoopSphereMap_apply_quotient]
  let R := (red (d + 2) x : SSet)
  let K := R.normalizedChainComplex IntModule
  let v : IntModule ⟶ K.X (d + 2) := R.ιNormalizedChainComplex b
  obtain ⟨c, hc⟩ := sphereMapSimplexCycle_exists_boundary d f hzero
  have hv : ∃ c' : K.X (d + 3), K.d (d + 3) (d + 2) c' = v 1 := by
    apply (reducedNormalizedSingularChains_boundary_iff (d + 2) x hπ (d + 2) (v 1)).mpr
    refine ⟨c, hc.trans ?_⟩
    exact (ConcreteCategory.congr_hom (SSet.ι_normalizedChainComplexMap_f
      (red (d + 2) x).ι IntModule b) 1).symm
  obtain ⟨c', hc'⟩ := hv
  have he := redLoop_class_eq_zero_of_boundary (d + 1) x b c' hc'
  rw [hb] at he
  exact he

/-- The homology Whitehead criterion for a point and a finite realization. -/
theorem finiteRealization_contractible_of_acyclic {V : Type} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) [SimplyConnectedSpace (geometricRealization K)]
    (hH : ∀ n : ℕ, 0 < n → IsZero (integralSingularHomology n (geometricRealization K))) :
    ContractibleSpace (geometricRealization K) := by
  let w (n : ℕ) : integralSingularHomology n (EuclideanSphereModel n) :=
    match n with
    | 0 => 0
    | 1 => 0
    | d + 2 => (simplexSphereOrientationIso d).hom 1
  apply finiteRealization_contractible_of_acyclic_of_hurewiczInjective K hH w
  intro n hn hπ x
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 2 := ⟨n - 2, by omega⟩
  exact sphericalHurewicz_injective (x := x) d (simplexSphereOrientationIso d)
    (fun k hk hkn => hπ k hk hkn x)


end

end DaisyRips
