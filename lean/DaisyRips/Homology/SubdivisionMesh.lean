/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BarycentricMap
import DaisyRips.Homology.SingularSimplexLocality
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecificLimits.Basic

open ContinuousMap Convexity
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe w v u

namespace DaisyRips

/-- Actual coordinate ℓ1 distance between finite probability distributions. -/
noncomputable def simplexL1Distance {I : Type*} [Fintype I]
    (x y : StdSimplex ℝ I) : ℝ := ∑ i, |x.weights i - y.weights i|

theorem simplexL1Distance_nonneg {I : Type*} [Fintype I] (x y : StdSimplex ℝ I) :
    0 ≤ simplexL1Distance x y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem simplexL1Distance_le_two {I : Type*} [Fintype I] (x y : StdSimplex ℝ I) :
    simplexL1Distance x y ≤ 2 := by
  calc
    _ ≤ ∑ i, (x.weights i + y.weights i) := by
      apply Finset.sum_le_sum
      intro i _
      have hx : (0 : ℝ) ≤ x.weights i := x.nonneg i
      have hy : (0 : ℝ) ≤ y.weights i := y.nonneg i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 2 := by rw [Finset.sum_add_distrib, x.total_of_fintype, y.total_of_fintype]; norm_num

/-- The actual finite-coordinate sup metric is bounded by coordinate ℓ1. -/
theorem simplexCoordinateDist_le_L1 {I : Type*} [Fintype I] (x y : StdSimplex ℝ I) :
    dist (fun i => x.weights i) (fun i => y.weights i) ≤ simplexL1Distance x y := by
  apply (dist_pi_le_iff (simplexL1Distance_nonneg x y)).mpr
  intro i
  rw [Real.dist_eq]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (x.weights j - y.weights j))
    (Finset.mem_univ i)

/-- A shared mass at one actual output vertex contracts the actual affine
stochastic map in ℓ1. No subdivision or chain-level conclusion is assumed. -/
theorem simplexBarycentricMap_commonMass_contract
    {I J : Type*} [Fintype I] [Fintype J]
    (m : I → StdSimplex ℝ J) (p : J) (ε : ℝ)
    (_hε : 0 ≤ ε) (hm : ∀ i, ε ≤ (m i).weights p)
    (x y : StdSimplex ℝ I) :
    simplexL1Distance (simplexBarycentricMap m x) (simplexBarycentricMap m y) ≤
      (1 - ε) * simplexL1Distance x y := by
  classical
  let b : I → J → ℝ := fun i j => (m i).weights j - if j = p then ε else 0
  let d : I → ℝ := fun i => x.weights i - y.weights i
  have hb (i : I) (j : J) : 0 ≤ b i j := by
    by_cases hj : j = p
    · subst j; simpa [b] using sub_nonneg.mpr (hm i)
    · simp [b, hj]
  have hbt (i : I) : ∑ j, b i j = 1 - ε := by
    simp [b, Finset.sum_sub_distrib, StdSimplex.total_of_fintype]
  have hdt : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, x.total_of_fintype, y.total_of_fintype, sub_self]
  have hd (j : J) :
      (simplexBarycentricMap m x).weights j - (simplexBarycentricMap m y).weights j =
        ∑ i, d i * b i j := by
    have hz : (∑ i, d i * (if j = p then ε else 0)) = 0 := by
      rw [← Finset.sum_mul, hdt, zero_mul]
    rw [simplexBarycentricMap_weights, simplexBarycentricMap_weights]
    symm
    calc
      _ = (∑ i, d i * (m i).weights j) - ∑ i, d i * (if j = p then ε else 0) := by
        simp only [b, mul_sub, Finset.sum_sub_distrib]
      _ = ∑ i, d i * (m i).weights j := by rw [hz, sub_zero]
      _ = _ := by simp only [d, sub_mul, Finset.sum_sub_distrib]
  calc
    _ = ∑ j, |∑ i, d i * b i j| := by simp only [simplexL1Distance, hd]
    _ ≤ ∑ j, ∑ i, |d i| * b i j := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ i, |d i * b i j| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp only [abs_mul, abs_of_nonneg (hb _ _)]
    _ = ∑ i, |d i| * (∑ j, b i j) := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = _ := by simp only [hbt, ← Finset.sum_mul, d, simplexL1Distance]; ring

/-- The actual barycenter of the nonempty prefix of vertices in a permutation.
Its weight is the reciprocal of the prefix cardinality, on precisely that prefix. -/
noncomputable def flagBarycenter (n : ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : StdSimplex ℝ (Fin (n + 1)) := by
  classical
  let w : Fin (n + 1) → ℝ := fun v =>
    if p.symm v ≤ i then ((i.val + 1 : ℕ) : ℝ)⁻¹ else 0
  refine ⟨Finsupp.equivFunOnFinite.symm w, ?_, ?_⟩
  · intro v
    change 0 ≤ w v
    unfold w
    split_ifs <;> positivity
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ v, w v) = 1
    rw [Fintype.sum_equiv p.symm w
      (fun v => if v ≤ i then ((i.val + 1 : ℕ) : ℝ)⁻¹ else 0) (by intro v; rfl)]
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun v : Fin (n + 1) => v ≤ i) = Finset.Iic i := by
      ext v
      simp
    rw [heq, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

@[simp] theorem flagBarycenter_weights (n : ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (i v : Fin (n + 1)) :
    (flagBarycenter n p i).weights v =
      if p.symm v ≤ i then ((i.val + 1 : ℕ) : ℝ)⁻¹ else 0 := rfl

@[simp] theorem flagBarycenter_first_weight (n : ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    (flagBarycenter n p i).weights (p 0) = ((i.val + 1 : ℕ) : ℝ)⁻¹ := by
  simp

/-- The actual continuous affine map of one barycentric flag simplex. -/
noncomputable def flagSubdivisionMap (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 1))) :=
  simplexBarycentricContinuousMap (flagBarycenter n p)

noncomputable def subdivisionRatio (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)

theorem subdivisionRatio_nonneg (n : ℕ) : 0 ≤ subdivisionRatio n := by
  unfold subdivisionRatio
  positivity

theorem subdivisionRatio_lt_one (n : ℕ) : subdivisionRatio n < 1 := by
  unfold subdivisionRatio
  apply (div_lt_one (by positivity)).mpr
  linarith

theorem flagSubdivisionMap_contract (n : ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (x y : StdSimplex ℝ (Fin (n + 1))) :
    simplexL1Distance (flagSubdivisionMap n p x) (flagSubdivisionMap n p y) ≤
      subdivisionRatio n * simplexL1Distance x y := by
  have hm (i : Fin (n + 1)) :
      ((n : ℝ) + 1)⁻¹ ≤ (flagBarycenter n p i).weights (p 0) := by
    rw [flagBarycenter_first_weight]
    have hi : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have hle : (((i.val + 1 : ℕ) : ℝ)) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Nat.succ_le_of_lt i.is_lt)
    simpa only [one_div] using one_div_le_one_div_of_le hi hle
  have hr : 1 - ((n : ℝ) + 1)⁻¹ = subdivisionRatio n := by
    unfold subdivisionRatio
    field_simp
    ring
  change simplexL1Distance (simplexBarycentricMap (flagBarycenter n p) x)
    (simplexBarycentricMap (flagBarycenter n p) y) ≤ subdivisionRatio n * simplexL1Distance x y
  simpa only [hr] using
    simplexBarycentricMap_commonMass_contract (flagBarycenter n p) (p 0)
      (((n : ℝ) + 1)⁻¹) (by positivity) hm x y

/-- An actual finite composition of actual affine flag maps. No signed
chain subdivision operator is part of this definition. -/
noncomputable def iteratedFlagMap (n : ℕ) : List (Equiv.Perm (Fin (n + 1))) →
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 1))) := fun l =>
  match l with
  | [] => ContinuousMap.id _
  | p :: l => (flagSubdivisionMap n p).comp (iteratedFlagMap n l)

theorem iteratedFlagMap_contract (n : ℕ) (l : List (Equiv.Perm (Fin (n + 1))))
    (x y : StdSimplex ℝ (Fin (n + 1))) :
    simplexL1Distance (iteratedFlagMap n l x) (iteratedFlagMap n l y) ≤
      (subdivisionRatio n) ^ l.length * simplexL1Distance x y := by
  induction l with
  | nil => simp [iteratedFlagMap]
  | cons p l ih =>
    change simplexL1Distance (flagSubdivisionMap n p (iteratedFlagMap n l x))
      (flagSubdivisionMap n p (iteratedFlagMap n l y)) ≤ _
    calc
      _ ≤ subdivisionRatio n * simplexL1Distance (iteratedFlagMap n l x)
          (iteratedFlagMap n l y) := flagSubdivisionMap_contract n p _ _
      _ ≤ subdivisionRatio n * ((subdivisionRatio n)^l.length * simplexL1Distance x y) :=
        mul_le_mul_of_nonneg_left ih (subdivisionRatio_nonneg n)
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

theorem iteratedFlagMap_mesh_le (n : ℕ) (l : List (Equiv.Perm (Fin (n + 1))))
    (x y : StdSimplex ℝ (Fin (n + 1))) :
    simplexL1Distance (iteratedFlagMap n l x) (iteratedFlagMap n l y) ≤
      2 * (subdivisionRatio n) ^ l.length := by
  calc
    _ ≤ (subdivisionRatio n)^l.length * simplexL1Distance x y := iteratedFlagMap_contract n l x y
    _ ≤ (subdivisionRatio n)^l.length * 2 :=
      mul_le_mul_of_nonneg_left (simplexL1Distance_le_two x y)
        (pow_nonneg (subdivisionRatio_nonneg n) _)
    _ = _ := mul_comm _ _

/-- Every flag sequence of one sufficiently large common finite depth has
uniformly small actual coordinate mesh, including the zero-simplex case. -/
theorem exists_flagMesh_depth (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ l : List (Equiv.Perm (Fin (n + 1))), l.length = k →
      ∀ x y, dist (fun v => (iteratedFlagMap n l x).weights v)
        (fun v => (iteratedFlagMap n l y).weights v) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (subdivisionRatio_lt_one n)
  refine ⟨k, ?_⟩
  intro l hl x y
  have hb := (simplexCoordinateDist_le_L1 (iteratedFlagMap n l x)
    (iteratedFlagMap n l y)).trans (iteratedFlagMap_mesh_le n l x y)
  rw [hl] at hb
  exact hb.trans_lt (by linarith)

/-- For an actual finite family of singular simplices, one common finite
flag depth makes EVERY resulting actual precomposition small for the cover.
This is a geometric/locality statement, without a chain-operator assertion. -/
theorem finiteSingularSimplex_flag_depth {ι : Type*}
    (X : TopCat.{w}) (n : ℕ) (F : Finset ι)
    (σ : ι → (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n) ⟶ X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    ∃ k : ℕ, ∀ i ∈ F, ∀ l : List (Equiv.Perm (Fin (n + 1))), l.length = k →
      singularSimplexPrecompose X (σ i) (iteratedFlagMap n l) ∈
        (smallSingularSubset X U V).obj (Opposite.op (SimplexCategory.mk n)) := by
  obtain ⟨ε, hε, hlocal⟩ := finiteSingularSimplex_openCover_locality X n F σ U V hU hV hcover
  obtain ⟨k, hk⟩ := exists_flagMesh_depth n ε hε
  exact ⟨k, fun i hi l hl => hlocal i hi n (iteratedFlagMap n l) (hk l hl)⟩

/-- The resulting ACTUAL singular generators factor through the ACTUAL
small-chain inclusion. No signed subdivision, boundary identity or chain
homotopy is assumed in this finite-family generator statement. -/
theorem finiteSingularSimplex_flag_generators_lift
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
    {ι : Type*} (X : TopCat.{w}) (n : ℕ) (F : Finset ι)
    (σ : ι → (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n) ⟶ X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    ∃ k : ℕ, ∀ i ∈ F, ∀ l : List (Equiv.Perm (Fin (n + 1))), l.length = k →
      ∃ g : R ⟶ (smallSingularChainComplex R X U V).X n,
        g ≫ (smallSingularToAll R X U V).f n =
          (TopCat.toSSet.obj X).ιChainComplex
            (singularSimplexPrecompose X (σ i) (iteratedFlagMap n l)) := by
  obtain ⟨k, hk⟩ := finiteSingularSimplex_flag_depth X n F σ U V hU hV hcover
  refine ⟨k, ?_⟩
  intro i hi l hl
  exact smallSingularGenerator_lifts R X U V n _ (hk i hi l hl)

end DaisyRips
