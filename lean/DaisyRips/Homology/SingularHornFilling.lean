/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationFaceUnion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Topology.Order.Lattice

open CategoryTheory Convexity
open scoped Classical Simplicial

namespace DaisyRips

noncomputable section

/-- Barycentric coordinates on the realization of a horn. -/
def simplexCoordinateHorn (n : ℕ) (i : Fin (n + 1)) : Set (StdSimplex ℝ (Fin (n + 1))) :=
  {x | ∃ j ≠ i, x.weights j = 0}

/-- The realization of a simplicial horn includes precisely the indicated
coordinate faces, with their actual subspace topology. -/
theorem simplexHornCoordinates (n : ℕ) (i : Fin (n + 1)) :
    Topology.IsClosedEmbedding (simplexSubcomplexCoordinates (SSet.horn n i)) ∧
      Set.range (simplexSubcomplexCoordinates (SSet.horn n i)) = simplexCoordinateHorn n i := by
  let J : Finset (Fin (n + 1)) := {i}ᶜ
  let F : Finset (Finset (Fin (n + 1))) := J.image fun j => {j}ᶜ
  have hK : F.sup SSet.stdSimplex.face = SSet.horn n i := by
    rw [SSet.horn_eq_iSup, Finset.sup_image, Finset.sup_eq_iSup]
    apply le_antisymm
    · refine iSup_le fun j => iSup_le fun hj => ?_
      exact le_iSup_of_le ⟨j, by simpa [J] using hj⟩ le_rfl
    · refine iSup_le fun j => ?_
      have hj : j.val ≠ i := j.prop
      exact le_iSup_of_le j.val (le_iSup_of_le (by simpa [J] using hj) le_rfl)
  have hP : F.sup simplexCoordinateFace = simplexCoordinateHorn n i := by
    ext x
    rw [Finset.sup_image, Finset.sup_eq_iSup]
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop, Function.comp_apply,
      simplexCoordinateFace, simplexCoordinateHorn, Set.mem_ofPred_eq]
    change (∃ j, j ∈ J ∧ x.weights.support ⊆ ({j}ᶜ : Finset _)) ↔ ∃ j ≠ i, x.weights j = 0
    constructor
    · rintro ⟨j, hj, hs⟩
      refine ⟨j, by simpa [J] using hj, not_ne_iff.mp (fun h => ?_)⟩
      simpa using hs (Finsupp.mem_support_iff.mpr h)
    · rintro ⟨j, hj, hzero⟩
      refine ⟨j, by simpa [J] using hj, fun k hk => ?_⟩
      rw [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hk) hzero
  rw [← hK, ← hP]
  exact simplexFaceUnionCoordinates F

private def hornMinimum (n : ℕ) (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) : ℝ :=
  ({i}ᶜ : Finset (Fin (n + 2))).inf' (by simp [Finset.nonempty_iff_ne_empty, Finset.compl_eq_empty_iff])
    x.weights

private theorem hornMinimum_nonneg (n : ℕ) (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) :
    0 ≤ hornMinimum n i x :=
  Finset.le_inf' _ _ fun j _ => x.weights_nonneg j

private theorem hornMinimum_le (n : ℕ) (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2)))
    (j : Fin (n + 2)) (hj : j ≠ i) : hornMinimum n i x ≤ x.weights j :=
  Finset.inf'_le _ (by simpa using hj)

private theorem hornMinimum_continuous (n : ℕ) (i : Fin (n + 2)) :
    Continuous (hornMinimum n i) :=
  Continuous.finset_inf'_apply _ fun j _ => StdSimplex.continuous_weights_apply ℝ j

private def hornRetractWeights (n : ℕ) (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2)))
    (j : Fin (n + 2)) : ℝ :=
  x.weights j + (if j = i then ((n + 1 : ℕ) : ℝ) else -1) * hornMinimum n i x

private def hornRetractSimplex (n : ℕ) (i : Fin (n + 2))
    (x : StdSimplex ℝ (Fin (n + 2))) : StdSimplex ℝ (Fin (n + 2)) :=
  ⟨Finsupp.equivFunOnFinite.symm (hornRetractWeights n i x),
    fun j => by
      change 0 ≤ hornRetractWeights n i x j
      by_cases hj : j = i
      · rw [hornRetractWeights, ite_eq_left hj]
        exact add_nonneg (x.weights_nonneg j) (mul_nonneg (by positivity) (hornMinimum_nonneg n i x))
      · simpa [hornRetractWeights, hj, sub_eq_add_neg] using
          sub_nonneg.mpr (hornMinimum_le n i x j hj),
    by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      change ∑ j, hornRetractWeights n i x j = 1
      simp only [hornRetractWeights, Finset.sum_add_distrib, x.total_of_fintype, ← Finset.sum_mul]
      have hsum : ∑ j : Fin (n + 2), (if j = i then ((n + 1 : ℕ) : ℝ) else -1) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        rw [Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp
      rw [hsum, zero_mul, add_zero]⟩

/-- Transfer the least of the non-distinguished barycentric weights to
the distinguished vertex. This retracts the closed simplex onto its horn. -/
def simplexCoordinateHornRetraction (n : ℕ) (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 2)), simplexCoordinateHorn (n + 1) i) := by
  have hm (x : StdSimplex ℝ (Fin (n + 2))) :
      hornRetractSimplex n i x ∈ simplexCoordinateHorn (n + 1) i := by
    obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf'
      (s := ({i}ᶜ : Finset (Fin (n + 2)))) (by
        simp [Finset.nonempty_iff_ne_empty, Finset.compl_eq_empty_iff]) x.weights
    have hji : j ≠ i := by simpa using hj
    refine ⟨j, hji, ?_⟩
    change hornRetractWeights n i x j = 0
    have h' : hornMinimum n i x = x.weights j := h
    simp [hornRetractWeights, hji, h']
  refine ⟨fun x => ⟨hornRetractSimplex n i x, hm x⟩, ?_⟩
  apply Continuous.subtype_mk
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff.mpr
  refine continuous_pi fun j => ?_
  change Continuous (fun x => hornRetractWeights n i x j)
  exact (StdSimplex.continuous_weights_apply ℝ j).add
    (continuous_const.mul (hornMinimum_continuous n i))

@[simp]
theorem simplexCoordinateHornRetraction_on_horn (n : ℕ) (i : Fin (n + 2))
    (x : simplexCoordinateHorn (n + 1) i) : simplexCoordinateHornRetraction n i x.val = x := by
  obtain ⟨j, hj, hz⟩ := x.prop
  have hm : hornMinimum n i x.val = 0 :=
    le_antisymm (hz ▸ hornMinimum_le n i x.val j hj) (hornMinimum_nonneg n i x.val)
  apply Subtype.ext
  apply StdSimplex.ext
  ext k
  change hornRetractWeights n i x.val k = _
  simp [hornRetractWeights, hm]

/-- Every topological singular simplicial set is Kan. Horn fillers are
adjoint to extension along the geometric horn retraction. -/
theorem singularSSet_kanComplex (X : TopCat.{0}) : SSet.KanComplex (TopCat.toSSet.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let K := SSet.horn (n + 1) i
  let j := simplexSubcomplexCoordinates K
  let E := (simplexHornCoordinates (n + 1) i).1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (simplexHornCoordinates (n + 1) i).2)
  let r : SSet.toTop.obj (Δ[n + 1] : SSet) ⟶ SSet.toTop.obj (K : SSet) :=
    TopCat.ofHom ⟨fun y => E.symm (simplexCoordinateHornRetraction n i (⦋n + 1⦌.toTopHomeo y)),
      E.symm.continuous.comp ((simplexCoordinateHornRetraction n i).continuous.comp
        ⦋n + 1⦌.toTopHomeo.continuous)⟩
  have hr : SSet.toTop.map K.ι ≫ r = 𝟙 _ := by
    apply TopCat.hom_ext
    ext y : 1
    change E.symm (simplexCoordinateHornRetraction n i (j y)) = y
    have he : (E y).val = j y := rfl
    rw [← he, simplexCoordinateHornRetraction_on_horn, E.symm_apply_apply]
  let a := (sSetTopAdj.homEquiv _ _).symm hf.desc
  let g := sSetTopAdj.homEquiv _ _ (r ≫ a)
  have hg : K.ι ≫ g = hf.desc := by
    dsimp only [g]
    rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, hr, Category.id_comp]
    exact (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  refine ⟨g, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hg]
  exact hf.ι_desc j hj

open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

private theorem hornOneZero_ι :
    (SSet.horn.{0} 1 (0 : Fin 2)).ι = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext1 m
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨⟨m⟩⟩ := m
  apply DFunLike.ext
  intro k
  change z.val k = 0
  obtain ⟨j, hj, h⟩ := (SSet.mem_horn_iff_notMem_range z.val 0).mp z.prop
  have hj' : j = 1 := Fin.eq_one_of_ne_zero j hj
  subst j
  by_contra hk
  exact h ⟨k, Fin.eq_one_of_ne_zero _ hk⟩

/-- A simplicial homotopy into a Kan complex extends from any subcomplex
when its initial map already extends. -/
theorem kanSSet_homotopyExtension
    {X Y : SSet.{0}} [SSet.KanComplex Y] (A : X.Subcomplex)
    (f : X ⟶ Y) (H : (A : SSet) ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = A.ι ≫ f) :
    ∃ G : X ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ G = f ∧ A.ι ▷ Δ[1] ≫ G = H := by
  let T := SSet.horn.{0} 1 (0 : Fin 2)
  let U := A.unionProd T
  have hTi : T.ι = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := hornOneZero_ι
  have hfac (K : SSet.{0}) : K ◁ T.ι = fst K T ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hTi]
  let E := SSet.Subcomplex.unionProd.isPushout A T
  have hcompat : A.ι ▷ (T : SSet) ≫ fst X T ≫ f = (A : SSet) ◁ T.ι ≫ H := by
    rw [hfac, Category.assoc, h₀, ← Category.assoc]
    rfl
  let j := E.desc (fst X T ≫ f) H hcompat
  let sq : CommSq j U.ι (terminal.from Y) (terminal.from (X ⊗ Δ[1])) := ⟨by subsingleton⟩
  let : HasLiftingProperty U.ι (terminal.from Y) :=
    SSet.anodyneExtensions_unionProd_ι A T (SSet.anodyneExtensions.horn_ι (0 : Fin 2))
      _ (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  let G := sq.lift
  have hG : U.ι ≫ G = j := sq.fac_left
  have hG₀ : X ◁ T.ι ≫ G = fst X T ≫ f := by
    rw [← SSet.Subcomplex.unionProd.ι₁_ι A T, Category.assoc, hG]
    exact E.inl_desc _ _ _
  have hx : (SSet.stdSimplex.obj₀Equiv.symm 0) ∈ T.obj (Opposite.op ⦋0⦌) := by
    apply (SSet.mem_horn_iff_notMem_range _ 0).mpr
    refine ⟨1, by decide, ?_⟩
    rintro ⟨_, hk⟩
    change (0 : Fin 2) = 1 at hk
    exact (by decide : (0 : Fin 2) ≠ 1) hk
  let s : X ⟶ X ⊗ (T : SSet) := lift (𝟙 X)
    (SSet.const ⟨SSet.stdSimplex.obj₀Equiv.symm 0, hx⟩)
  have hs : s ≫ fst X T = 𝟙 X := rfl
  refine ⟨G, ?_, ?_⟩
  · have hs' : s ≫ (X ◁ T.ι) = SSet.ι₀ := by
      rw [hfac, ← Category.assoc, hs, Category.id_comp]
    calc
      SSet.ι₀ ≫ G = s ≫ X ◁ T.ι ≫ G := by rw [← Category.assoc, hs']
      _ = f := by rw [hG₀, ← Category.assoc, hs, Category.id_comp]
  · rw [← SSet.Subcomplex.unionProd.ι₂_ι A T, Category.assoc, hG]
    exact E.inr_desc _ _ _


end
end DaisyRips
