/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BoundaryNormalizedChains
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Dimension.Basic
import DaisyRips.Homology.IntegralHomologyModels

open AlgebraicTopology CategoryTheory HomologicalComplex
open scoped Classical Simplicial

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- The coefficient of one nondegenerate simplex in the actual normalized chains. -/
def normalizedSimplexCoefficient {X : SSet.{0}} {n : ℕ} (x : X.nonDegenerate n) :
    (X.normalizedChainComplex ℤₘ).X n ⟶ ℤₘ :=
  normalizedChainsDesc X ℤₘ n (fun y => if y = x then 𝟙 _ else 0)

@[reassoc]
theorem normalizedSimplexCoefficient_ι {X : SSet.{0}} {n : ℕ}
    (x : X.nonDegenerate n) (y : X _⦋n⦌) :
    X.ιNormalizedChainComplex y ≫ normalizedSimplexCoefficient x =
      if y = x.val then 𝟙 _ else 0 := by
  by_cases hy : y ∈ X.nonDegenerate n
  · rw [normalizedSimplexCoefficient, ← show (⟨y, hy⟩ : X.nonDegenerate n).val = y from rfl,
      normalizedChainsDesc_ι]
    simp [Subtype.ext_iff]
  · have hne : y ≠ x.val := fun h => hy (h.symm ▸ x.prop)
    rw [X.ιNormalizedChainComplex_eq_zero y ((X.mem_degenerate_iff_notMem_nonDegenerate y).2 hy)]
    simp [hne]

/-- A nondegenerate simplex that is no face of a nondegenerate coface
has coefficient zero in every boundary. -/
theorem normalizedSimplexCoefficient_comp_d_eq_zero {X : SSet.{0}} {n : ℕ}
    (x : X.nonDegenerate n)
    (hx : ∀ (y : X.nonDegenerate (n + 1)) (i : Fin (n + 2)), X.δ i y.val ≠ x.val) :
    (X.normalizedChainComplex ℤₘ).d (n + 1) n ≫ normalizedSimplexCoefficient x = 0 := by
  apply SSet.normalizedChainComplex_hom_ext
  intro y hy
  rw [← Category.assoc, SSet.ιNormalizedChainComplex_d, Preadditive.sum_comp]
  simp [normalizedSimplexCoefficient_ι, hx ⟨y, hy⟩]

set_option backward.isDefEq.respectTransparency false in
/-- The maximal simplex coefficient descends to normalized homology. -/
def normalizedHomologySimplexCoefficient {X : SSet.{0}} {n : ℕ}
    (x : X.nonDegenerate n)
    (hx : ∀ (y : X.nonDegenerate (n + 1)) (i : Fin (n + 2)), X.δ i y.val ≠ x.val) :
    (X.normalizedChainComplex ℤₘ).homology n ⟶ ℤₘ := by
  let K := X.normalizedChainComplex ℤₘ
  let S := K.sc n
  let t : S.X₂ ⟶ ℤₘ := normalizedSimplexCoefficient x
  have ht : S.f ≫ t = 0 := by
    change K.d ((ComplexShape.down ℕ).prev n) n ≫ normalizedSimplexCoefficient x = 0
    rw [ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
      normalizedSimplexCoefficient_comp_d_eq_zero x hx]
  exact S.descHomology (S.iCycles ≫ t) (by rw [← Category.assoc, ShortComplex.toCycles_i, ht])

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem homologyπ_normalizedHomologySimplexCoefficient {X : SSet.{0}} {n : ℕ}
    (x : X.nonDegenerate n)
    (hx : ∀ (y : X.nonDegenerate (n + 1)) (i : Fin (n + 2)), X.δ i y.val ≠ x.val) :
    (X.normalizedChainComplex ℤₘ).homologyπ n ≫ normalizedHomologySimplexCoefficient x hx =
      (X.normalizedChainComplex ℤₘ).iCycles n ≫ normalizedSimplexCoefficient x :=
  by simp only [HomologicalComplex.homologyπ, HomologicalComplex.iCycles,
    normalizedHomologySimplexCoefficient, ShortComplex.π_descHomology]


/-- Swap the chosen vertex in the given opposite pair. -/
def flipFacetBit {n : ℕ} (i : Fin (n + 2))
    (b : Fin (n + 2) → Bool) : Fin (n + 2) → Bool :=
  Function.update b i (!b i)

private theorem flipFacetBit_self {n : ℕ} (i : Fin (n + 2)) (b : Fin (n + 2) → Bool) :
    flipFacetBit i (flipFacetBit i b) = b := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [flipFacetBit]
  · simp [flipFacetBit, Function.update_of_ne hj]

private theorem flipFacetBit_ne {n : ℕ} (i : Fin (n + 2)) (b : Fin (n + 2) → Bool) :
    flipFacetBit i b ≠ b := by
  intro h
  have hi := congrFun h i
  cases hbi : b i <;> simp [flipFacetBit, hbi] at hi

/-- The product of the signs on the selected vertices. -/
def facetSign {n : ℕ} (b : Fin (n + 2) → Bool) : ℤ :=
  ∏ i, if b i then 1 else -1

@[simp] theorem facetSign_all_true (n : ℕ) : facetSign (n := n) (fun _ => true) = 1 := by
  simp [facetSign]

private theorem facetSign_flipFacetBit {n : ℕ} (i : Fin (n + 2)) (b : Fin (n + 2) → Bool) :
    facetSign (flipFacetBit i b) = -facetSign b := by
  let w (a : Bool) : ℤ := if a then 1 else -1
  have hupdate : (fun j => w (Function.update b i (!b i) j)) =
      Function.update (fun j => w (b j)) i (w (!b i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  change ∏ j, w (Function.update b i (!b i) j) = -(∏ j, w (b j))
  rw [hupdate, Finset.prod_update_of_mem (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => w (b j)) (Finset.mem_univ i)]
  cases hbi : b i <;> simp [w, Finset.sdiff_singleton_eq_erase]

/-- The oriented sum of the facets of a cross-polytope boundary. Each of the
`n+2` pairs contributes one vertex to every facet. -/
def oppositePairFacetChain {X : SSet.{0}} {n : ℕ}
    (facet : (Fin (n + 2) → Bool) → X _⦋n + 1⦌) :
    ℤₘ ⟶ (X.normalizedChainComplex ℤₘ).X (n + 1) :=
  ∑ b, facetSign b • X.ιNormalizedChainComplex (facet b)

/-- Opposite choices in the omitted pair produce the same ridge and
opposite signs, so the oriented facet chain has no boundary. -/
theorem oppositePairFacetChain_d_eq_zero {X : SSet.{0}} {n : ℕ}
    (facet : (Fin (n + 2) → Bool) → X _⦋n + 1⦌)
    (hface : ∀ b i, X.δ i (facet (flipFacetBit i b)) = X.δ i (facet b)) :
    oppositePairFacetChain facet ≫ (X.normalizedChainComplex ℤₘ).d (n + 1) n = 0 := by
  classical
  simp only [oppositePairFacetChain, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ιNormalizedChainComplex_d, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_ninvolution (flipFacetBit i)
  · intro b
    rw [facetSign_flipFacetBit, hface, neg_smul, add_neg_cancel]
  · exact fun b _ => flipFacetBit_ne i b
  · simp
  · exact flipFacetBit_self i

/-- If the facets have distinct vertex lists, the selected label has its
expected coefficient in the oriented chain. -/
theorem oppositePairFacetChain_coefficient {X : SSet.{0}} {n : ℕ}
    (facet : (Fin (n + 2) → Bool) → X _⦋n + 1⦌) (hinj : Function.Injective facet)
    (b : Fin (n + 2) → Bool) (hb : facet b ∈ X.nonDegenerate (n + 1)) :
    oppositePairFacetChain facet ≫ normalizedSimplexCoefficient ⟨facet b, hb⟩ =
      facetSign b • 𝟙 _ := by
  classical
  simp only [oppositePairFacetChain, Preadditive.sum_comp, Preadditive.zsmul_comp,
    normalizedSimplexCoefficient_ι, hinj.eq_iff]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [hcb]
  · simp


/-- The oriented cross-polytope chain determines a class in normalized homology. -/
def oppositePairHomologyCycle {X : SSet.{0}} {n : ℕ}
    (facet : (Fin (n + 2) → Bool) → X _⦋n + 1⦌)
    (hface : ∀ b i, X.δ i (facet (flipFacetBit i b)) = X.δ i (facet b)) :
    ℤₘ ⟶ (X.normalizedChainComplex ℤₘ).homology (n + 1) :=
  (X.normalizedChainComplex ℤₘ).liftCycles (oppositePairFacetChain facet) n (ComplexShape.next_eq' _ (by rfl))
    (oppositePairFacetChain_d_eq_zero facet hface) ≫
      (X.normalizedChainComplex ℤₘ).homologyπ (n + 1)

/-- A maximal all-true facet pairs with the oriented cross-polytope cycle
with coefficient one. -/
theorem oppositePairHomologyCycle_coefficient {X : SSet.{0}} {n : ℕ}
    (facet : (Fin (n + 2) → Bool) → X _⦋n + 1⦌)
    (hface : ∀ b i, X.δ i (facet (flipFacetBit i b)) = X.δ i (facet b))
    (hinj : Function.Injective facet)
    (hb : facet (fun _ => true) ∈ X.nonDegenerate (n + 1))
    (hmax : ∀ (y : X.nonDegenerate (n + 2)) (i : Fin (n + 3)),
      X.δ i y.val ≠ facet (fun _ => true)) :
    oppositePairHomologyCycle facet hface ≫
      normalizedHomologySimplexCoefficient ⟨facet (fun _ => true), hb⟩ hmax = 𝟙 _ := by
  rw [oppositePairHomologyCycle, Category.assoc, homologyπ_normalizedHomologySimplexCoefficient,
    HomologicalComplex.liftCycles_i_assoc, oppositePairFacetChain_coefficient facet hinj]
  simp [facetSign]

/-- A family with nonzero diagonal evaluations and zero off-diagonal
 evaluations contributes one independent class per index. -/
theorem integralRank_ge_card_of_diagonalEvaluations {ι M : Type} [Fintype ι]
    [AddCommGroup M] [Module ℤ M] (z : ι → M) (detector : ι → M →ₗ[ℤ] ℤ)
    (hdiag : ∀ i, detector i (z i) ≠ 0)
    (hoff : ∀ i j, j ≠ i → detector i (z j) = 0) :
    (Fintype.card ι : Cardinal) ≤ Module.rank ℤ M := by
  have hlin : LinearIndependent ℤ z := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hzero i
    have he := congrArg (detector i) hzero
    simp only [map_sum, map_smul, map_zero] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (hdiag i)
    · intro j _ hji
      simp [hoff i j hji]
    · simp
  simpa using hlin.cardinal_le_rank

/-- Evaluation after mapping a normalized cycle can be computed before
passing to homology. -/
theorem normalizedHomologySimplexCoefficient_map_cycle {X Y : SSet.{0}} {n m : ℕ}
    (g : X ⟶ Y) (z : ℤₘ ⟶ (X.normalizedChainComplex ℤₘ).X n)
    (hm : (ComplexShape.down ℕ).next n = m)
    (hz : z ≫ (X.normalizedChainComplex ℤₘ).d n m = 0)
    (y : Y.nonDegenerate n)
    (hy : ∀ (w : Y.nonDegenerate (n + 1)) (i : Fin (n + 2)), Y.δ i w.val ≠ y.val) :
    ((X.normalizedChainComplex ℤₘ).liftCycles z m hm hz ≫
      (X.normalizedChainComplex ℤₘ).homologyπ n) ≫
      homologyMap (SSet.normalizedChainComplexMap g ℤₘ) n ≫
        normalizedHomologySimplexCoefficient y hy =
      z ≫ (SSet.normalizedChainComplexMap g ℤₘ).f n ≫ normalizedSimplexCoefficient y := by
  simp only [Category.assoc, homologyπ_naturality_assoc,
    homologyπ_normalizedHomologySimplexCoefficient, cyclesMap_i_assoc, liftCycles_i_assoc]

/-- The maximal-face detector vanishes on the homology image of any
simplicial map that misses the selected simplex. -/
theorem normalizedHomologySimplexCoefficient_map_eq_zero {X Y : SSet.{0}} {n : ℕ}
    (g : X ⟶ Y) (y : Y.nonDegenerate n)
    (hy : ∀ (w : Y.nonDegenerate (n + 1)) (i : Fin (n + 2)), Y.δ i w.val ≠ y.val)
    (hmiss : ∀ w : X _⦋n⦌, g.app _ w ≠ y.val) :
    homologyMap (SSet.normalizedChainComplexMap g ℤₘ) n ≫
        normalizedHomologySimplexCoefficient y hy = 0 := by
  have hchain : (SSet.normalizedChainComplexMap g ℤₘ).f n ≫ normalizedSimplexCoefficient y = 0 := by
    apply SSet.normalizedChainComplex_hom_ext
    intro w _
    simp [SSet.ι_normalizedChainComplexMap_f_assoc, normalizedSimplexCoefficient_ι, hmiss]
  apply (cancel_epi ((X.normalizedChainComplex ℤₘ).homologyπ n)).mp
  simp [homologyπ_naturality_assoc, homologyπ_normalizedHomologySimplexCoefficient,
    cyclesMap_i_assoc, hchain]

end
end DaisyRips
