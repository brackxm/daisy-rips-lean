/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.ScaleThreeCubeRank
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Finiteness.Finsupp

open AlgebraicTopology CategoryTheory CategoryTheory.Limits ContinuousMap Finset
open scoped Classical Simplicial

namespace DaisyRips

/-- The homological Euler characteristic, computed from the integral Betti numbers. -/
noncomputable def integralHomologicalEulerCharacteristic (X : Type) [TopologicalSpace X] : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) fun k => integralSingularHomology k X

section
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]

private theorem finrank_range_add_finrank_ker {M N : Type}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module.Finite R M]
    (f : M →ₗ[R] N) :
    Module.finrank R f.range + Module.finrank R f.ker = Module.finrank R M := by
  let : Module.Finite R f.range :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  simpa only [Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _),
    Module.finrank] using congrArg Cardinal.toNat f.rank_range_add_rank_ker

private theorem shortComplex_finrank_eq (S : ShortComplex (ModuleCat.{0} R))
    [Module.Finite R S.X₁] [Module.Finite R S.X₂] :
    Module.finrank R S.X₂ = Module.finrank R S.homology +
      Module.finrank R S.f.hom.range + Module.finrank R S.g.hom.range := by
  have hg := finrank_range_add_finrank_ker S.g.hom
  have hq := Submodule.finrank_quotient_add_finrank S.moduleCatToCycles.range
  have hr := finrank_range_add_finrank_ker S.moduleCatToCycles
  have hf := finrank_range_add_finrank_ker S.f.hom
  have hk : S.moduleCatToCycles.ker = S.f.hom.ker := by
    ext x
    simp [ShortComplex.moduleCatToCycles, LinearMap.mem_ker]
  rw [hk] at hr
  have hh : Module.finrank R S.homology =
      Module.finrank R (S.g.hom.ker ⧸ S.moduleCatToCycles.range) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  rw [hh]
  omega

private noncomputable def boundaryRank (C : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) : ℕ :=
  Module.finrank R (C.d (k + 1) k).hom.range

private theorem chain_finrank_eq (C : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ k, Module.Finite R (C.X k)] (k : ℕ) :
    Module.finrank R (C.X k) = Module.finrank R (C.homology k) +
      Module.finrank R (C.d ((ComplexShape.down ℕ).prev k) k).hom.range +
      Module.finrank R (C.d k ((ComplexShape.down ℕ).next k)).hom.range := by
  exact @shortComplex_finrank_eq R _ _ _ (C.sc k)
    (inferInstanceAs (Module.Finite R (C.X ((ComplexShape.down ℕ).prev k))))
    (inferInstanceAs (Module.Finite R (C.X k)))

private theorem chain_finrank_zero (C : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ k, Module.Finite R (C.X k)] :
    Module.finrank R (C.X 0) = Module.finrank R (C.homology 0) + boundaryRank C 0 := by
  have h := chain_finrank_eq C 0
  rw [ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
    C.shape _ _ (show ¬ (ComplexShape.down ℕ).Rel 0 _ from by simp)] at h
  have hRankZero {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] :
      Module.finrank R (0 : M →ₗ[R] N).range = 0 := by
    rw [LinearMap.range_zero, finrank_bot]
  simp only [ModuleCat.hom_zero] at h
  rw [hRankZero, Nat.add_zero] at h
  exact h

private theorem chain_finrank_succ (C : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ k, Module.Finite R (C.X k)] (k : ℕ) :
    Module.finrank R (C.X (k + 1)) = Module.finrank R (C.homology (k + 1)) +
      boundaryRank C (k + 1) + boundaryRank C k := by
  have h := chain_finrank_eq C (k + 1)
  rw [ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel (k + 1 + 1) (k + 1) from rfl),
    ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)] at h
  exact h

private theorem chain_eulerPartial_sum (C : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ k, Module.Finite R (C.X k)] (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ)^k *
      ((Module.finrank R (C.X k) : ℤ) - Module.finrank R (C.homology k))) =
      (-1 : ℤ)^m * boundaryRank C m := by
  induction m with
  | zero =>
    simp [chain_finrank_zero C]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, chain_finrank_succ C m]
    push_cast
    rw [pow_succ]
    ring

private theorem chain_eulerChar_eq_homology (C : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ k, Module.Finite R (C.X k)] (m : ℕ)
    (hBound : ∀ k, m < k → Module.finrank R (C.X k) = 0) :
    C.eulerChar = C.homologyEulerChar := by
  have hChain : GradedObject.finrankSupport C.X ⊆ (Finset.range (m + 1) : Set ℕ) := by
    refine GradedObject.finrankSupport_subset_iff _ _ |>.mpr fun k hk => hBound k ?_
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hk
    omega
  have hHomology : GradedObject.finrankSupport (fun k => C.homology k) ⊆
      (Finset.range (m + 1) : Set ℕ) := by
    refine GradedObject.finrankSupport_subset_iff _ _ |>.mpr ?_
    intro k hk
    have hmk : m < k := by simpa [Finset.mem_range, Nat.succ_le_iff] using hk
    obtain k | k := k
    · omega
    · have h := chain_finrank_succ C k
      rw [hBound _ hmk] at h
      omega
  rw [C.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ hChain,
    C.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ hHomology, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hb : boundaryRank C m = 0 := by
    have he := finrank_range_add_finrank_ker (C.d (m + 1) m).hom
    rw [hBound _ (Nat.lt_succ_self m)] at he
    exact (Nat.add_eq_zero_iff.mp he).1
  change (∑ k ∈ Finset.range (m + 1), (-1 : ℤ)^k *
    ((Module.finrank R (C.X k) : ℤ) - Module.finrank R (C.homology k))) = 0
  rw [chain_eulerPartial_sum, hb]
  simp

end

private noncomputable def abstractComplexNondegenerateEquiv {V : Type} [Finite V] [DecidableEq V]
    {n : ℕ} (K : AbstractSimplicialComplex V) (e : V ↪ Fin (n + 1)) (k : ℕ) :
    (abstractComplexSubcomplex K e : SSet.{0}).nonDegenerate k ≃
      {S : Finset V // S ∈ K ∧ S.card = k + 1} := by
  let X := abstractComplexSubcomplex K e
  let E := SSet.stdSimplex.nonDegenerateEquiv'.{0} (n := n) (d := k)
  let A := {x : (Δ[n] : SSet.{0}).nonDegenerate k //
    x.val ∈ X.obj (Opposite.op ⦋k⦌)}
  let B := {S : {S : Finset (Fin (n + 1)) // S.card = k + 1} //
    ∃ T ∈ K, T.map e = S.val}
  let toAmbient : (X : SSet.{0}).nonDegenerate k ≃ A :=
    { toFun := fun x => ⟨⟨x.val.val, (X.mem_nonDegenerate_iff x.val).mp x.prop⟩, x.val.prop⟩
      invFun := fun x => ⟨⟨x.val.val, x.prop⟩, (X.mem_nonDegenerate_iff _).mpr x.val.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let toFaces : A ≃ B := E.subtypeEquiv (by
    intro x
    rw [mem_abstractComplexSubcomplex_iff K e]
    constructor
    · rintro ⟨S, hS, hval⟩
      let T := S.filter fun t => e t ∈ (E x).val
      have hMap : T.map e = (E x).val := by
        ext j
        constructor
        · intro hj
          obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hj
          exact (Finset.mem_filter.mp ht).2
        · intro hj
          obtain ⟨i, rfl⟩ := (SSet.stdSimplex.nonDegenerateEquiv'_iff x j).mp hj
          obtain ⟨t, ht, he⟩ := Finset.mem_map.mp (hval i)
          exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, he.symm ▸ hj⟩, he⟩
      have hCard : T.card = k + 1 := by rw [← Finset.card_map e, hMap, (E x).prop]
      exact ⟨T, (K.isRelLowerSet_faces hS).2 (Finset.filter_subset _ _)
        (Finset.card_pos.mp (by omega)), hMap⟩
    · rintro ⟨T, hT, hMap⟩
      exact ⟨T, hT, fun i => by
        rw [hMap]
        exact (SSet.stdSimplex.nonDegenerateEquiv'_iff x _).mpr ⟨i, rfl⟩⟩)
  let fromFaces : {S : Finset V // S ∈ K ∧ S.card = k + 1} ≃ B :=
    Equiv.ofBijective (fun S => ⟨⟨S.val.map e, by simpa using S.prop.2⟩, S.val, S.prop.1, rfl⟩)
      ⟨fun S T h => Subtype.ext (Finset.map_injective _ (congrArg (fun U : B => U.val.val) h)),
        fun S => by
          obtain ⟨T, hT, hMap⟩ := S.prop
          refine ⟨⟨T, hT, ?_⟩, ?_⟩
          · rw [← Finset.card_map e, hMap, S.val.prop]
          · exact Subtype.ext (Subtype.ext hMap)⟩
  exact toAmbient.trans (toFaces.trans fromFaces.symm)

private theorem abstractComplexNormalizedChain_finite_and_finrank {V : Type}
    [Fintype V] [DecidableEq V] {n : ℕ} (K : AbstractSimplicialComplex V)
    (e : V ↪ Fin (n + 1)) (k : ℕ) :
    let C := (abstractComplexSubcomplex K e : SSet.{0}).normalizedChainComplex (ModuleCat.of ℤ ℤ)
    Module.Finite ℤ (C.X k) ∧ Module.finrank ℤ (C.X k) =
      (Finset.univ.filter fun S : Finset V => S ∈ K ∧ S.card = k + 1).card := by
  classical
  let X : SSet.{0} := abstractComplexSubcomplex K e
  let faces := abstractComplexNondegenerateEquiv K e k
  let : Fintype (X.nonDegenerate k) := Fintype.ofEquiv _ faces.symm
  let iso := (X.isColimitCofanNormalizedChainComplex (ModuleCat.of ℤ ℤ) k).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X.nonDegenerate k))
  let : Module.Finite ℤ (ModuleCat.finsuppCocone ℤ ℤ (X.nonDegenerate k)).pt :=
    inferInstanceAs (Module.Finite ℤ (X.nonDegenerate k →₀ ℤ))
  refine ⟨Module.Finite.equiv iso.toLinearEquiv.symm, iso.toLinearEquiv.finrank_eq.trans ?_⟩
  change Module.finrank ℤ (X.nonDegenerate k →₀ ℤ) = _
  rw [Module.finrank_finsupp_self, Fintype.card_congr faces, Fintype.card_subtype]

/-- The alternating count of the nonempty faces of a finite abstract simplicial complex. -/
noncomputable def abstractComplexSimplexEulerCharacteristic {V : Type} [Fintype V]
    [DecidableEq V] (K : AbstractSimplicialComplex V) : ℤ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ)^k *
    ((Finset.univ.filter fun S : Finset V => S ∈ K ∧ S.card = k + 1).card : ℤ)

/-- The alternating simplex count equals the Euler characteristic of integral
singular homology of the realization. -/
theorem abstractComplexSimplexEulerCharacteristic_eq_homological {V : Type}
    [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V) :
    abstractComplexSimplexEulerCharacteristic K =
      integralHomologicalEulerCharacteristic (geometricRealization K) := by
  classical
  let e := (Fintype.equivFin V).toEmbedding.trans Fin.castSuccEmb
  let C := (abstractComplexSubcomplex K e : SSet.{0}).normalizedChainComplex (ModuleCat.of ℤ ℤ)
  let : ∀ k, Module.Finite ℤ (C.X k) :=
    fun k => (abstractComplexNormalizedChain_finite_and_finrank K e k).1
  have hRank (k : ℕ) := (abstractComplexNormalizedChain_finite_and_finrank K e k).2
  have hBound (k : ℕ) (hk : Fintype.card V < k) : Module.finrank ℤ (C.X k) = 0 := by
    rw [hRank k, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hS
    have := Finset.card_le_univ S
    omega
  have hSupport : GradedObject.finrankSupport C.X ⊆
      (Finset.range (Fintype.card V + 1) : Set ℕ) := by
    refine GradedObject.finrankSupport_subset_iff _ _ |>.mpr fun k hk => hBound k ?_
    simpa [Finset.mem_range, Nat.succ_le_iff] using hk
  calc
    abstractComplexSimplexEulerCharacteristic K = C.eulerChar := by
      rw [C.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ hSupport]
      unfold abstractComplexSimplexEulerCharacteristic
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ = (-1 : ℤ)^k * (Module.finrank ℤ (C.X k) : ℤ)
      rw [hRank k]
    _ = C.homologyEulerChar := chain_eulerChar_eq_homology C _ hBound
    _ = integralHomologicalEulerCharacteristic (geometricRealization K) := by
      unfold HomologicalComplex.homologyEulerChar integralHomologicalEulerCharacteristic
      unfold GradedObject.eulerChar
      congr 1
      funext k
      rw [(abstractComplexNormalizedHomologyIso K e k).toLinearEquiv.finrank_eq]

private theorem scaleThreeSphereWedge_homology_isZero (b c k : ℕ)
    (h0 : k ≠ 0) (h4 : k ≠ 4) (h7 : k ≠ 7) :
    IsZero (integralSingularHomology k (ScaleThreeSphereWedge b c)) := by
  have h := (biprod_isZero_iff _ _).mpr
    ⟨sphereBouquetIntegralPositiveHomology_isZero 4 b k h0 h4,
      sphereBouquetIntegralPositiveHomology_isZero 7 c k h0 h7⟩
  exact h.of_iso (pointedWedgeIntegralPositiveHomologyAdditivityIso
    (sphereBouquetBasepoint 4 b) (sphereBouquetBasepoint 7 c)
    (sphereBouquetPointedOpenContraction 4 b) (sphereBouquetPointedOpenContraction 7 c) k h0)

private theorem scaleThreeSphereWedge_finrank_zero (b c : ℕ) :
    Module.finrank ℤ (integralSingularHomology 0 (ScaleThreeSphereWedge b c)) = 1 := by
  let : PathConnectedSpace (SphereBouquet 4 b) := sphereBouquet_pathConnectedSpace _ (by decide) _
  let : PathConnectedSpace (SphereBouquet 7 c) := sphereBouquet_pathConnectedSpace _ (by decide) _
  let : PathConnectedSpace (ScaleThreeSphereWedge b c) := pointedWedge_pathConnectedSpace _ _
  let e := asIso ((TopCat.of (ScaleThreeSphereWedge b c)).singularHomology₀ε (ModuleCat.of ℤ ℤ))
  exact e.toLinearEquiv.finrank_eq.trans (by simp)

/-- A nonempty scale-three downset has Euler characteristic one plus its
four-sphere count minus its seven-sphere count. -/
theorem scaleThreeRips_downset_integralHomologicalEulerCharacteristic {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (hD : DownClosed D) (hne : D.Nonempty) :
    integralHomologicalEulerCharacteristic (geometricRealization (scaleThreeRipsComplex D)) =
      1 + (scaleThreeReplacementCount D : ℤ) - (coordinateCubes D 4).card := by
  let X := geometricRealization (scaleThreeRipsComplex D)
  let b := scaleThreeReplacementCount D
  let c := (coordinateCubes D 4).card
  let e : X ≃ₕ ScaleThreeSphereWedge b c := (scaleThreeRips_downset_wedge hD hne).some
  let G : CategoryTheory.GradedObject ℕ (ModuleCat ℤ) := fun k => integralSingularHomology k X
  let S : Finset ℕ := {0, 4, 7}
  have hsupport : GradedObject.finrankSupport G ⊆ (S : Set ℕ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro k hk
    have hne' : k ∉ S := hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hne'
    have hz := (scaleThreeSphereWedge_homology_isZero b c k hne'.1 hne'.2.1 hne'.2.2).of_iso
      (integralSingularHomologyIso k e)
    let := ModuleCat.isZero_iff_subsingleton.mp hz
    change Module.finrank ℤ (integralSingularHomology k X) = 0
    exact Module.finrank_zero_of_subsingleton
  change GradedObject.eulerChar (ComplexShape.down ℕ) G = _
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ G S hsupport]
  have h0 : Module.finrank ℤ (G 0) = 1 :=
    (integralSingularHomologyIso 0 e).toLinearEquiv.finrank_eq.trans
      (scaleThreeSphereWedge_finrank_zero b c)
  have h4 : Module.finrank ℤ (G 4) = b :=
    ((integralSingularHomologyIso 4 e ≪≫ scaleThreeSphereWedge_integralH4Iso b c).toLinearEquiv.finrank_eq).trans
      (by simp)
  have h7 : Module.finrank ℤ (G 7) = c :=
    ((integralSingularHomologyIso 7 e ≪≫ scaleThreeSphereWedge_integralH7Iso b c).toLinearEquiv.finrank_eq).trans
      (by simp)
  simp [S, h0, h4, h7, sub_eq_add_neg, add_assoc, b, c]

/-- The Euler-characteristic expression for the four-sphere multiplicity. -/
theorem scaleThreeReplacementCount_eq_eulerCharacteristic {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] (hD : DownClosed D) (hne : D.Nonempty) :
    (scaleThreeReplacementCount D : ℤ) =
      integralHomologicalEulerCharacteristic (geometricRealization (scaleThreeRipsComplex D)) -
        1 + (coordinateCubes D 4).card := by
  rw [scaleThreeRips_downset_integralHomologicalEulerCharacteristic hD hne]
  ring

/-- The order-free Euler formula for the four-sphere multiplicity, expressed
directly in terms of the alternating simplex count. -/
theorem scaleThreeReplacementCount_eq_simplexEulerCharacteristic {n : ℕ}
    {D : Set (Finset (Fin n))} [DecidablePred (· ∈ D)] [Fintype D]
    (hD : DownClosed D) (hne : D.Nonempty) :
    (scaleThreeReplacementCount D : ℤ) =
      abstractComplexSimplexEulerCharacteristic (scaleThreeRipsComplex D) - 1 +
        (coordinateCubes D 4).card := by
  rw [abstractComplexSimplexEulerCharacteristic_eq_homological]
  exact scaleThreeReplacementCount_eq_eulerCharacteristic hD hne

end DaisyRips
