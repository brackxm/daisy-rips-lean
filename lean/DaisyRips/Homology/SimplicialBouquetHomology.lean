/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplicialWedgeHomology
import DaisyRips.Homology.BoundaryRelativeHomology
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe w v u

namespace DaisyRips

/-- An actual simplicial set with a specified actual vertex map. -/
structure PointedSimplicialModel where
  space : SSet.{w}
  point : (Δ[0] : SSet.{w}) ⟶ space

/-- The vertex zero of the actual boundary of the four-simplex. -/
noncomputable def simplicialBoundaryFourPoint :
    (Δ[0] : SSet.{w}) ⟶ (SSet.boundary.{w} 4 : SSet) :=
  SSet.const ⟨SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 5),by
    rw [SSet.boundary_obj_eq_univ 0 4 (by decide)]
    trivial⟩

/-- Each new stage is the actual pointed pushout with one actual ∂Δ[4].
The zero stage is the actual standard point. -/
noncomputable def simplicialThreeBouquetModel : ℕ → PointedSimplicialModel.{w} := fun n =>
  match n with
  | 0 => ⟨Δ[0],𝟙 _⟩
  | n+1 =>
    let old := simplicialThreeBouquetModel n
    ⟨simplicialWedge old.point simplicialBoundaryFourPoint,
      old.point ≫ pushout.inl old.point simplicialBoundaryFourPoint⟩

noncomputable abbrev SimplicialThreeBouquet (n : ℕ) : SSet.{w} :=
  (simplicialThreeBouquetModel n).space

/-- Outside degree three, ordinary homology in degrees at least two
vanishes for the actual finite simplicial bouquet. -/
theorem simplicialThreeBouquet_homology_isZero
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (n k : ℕ) (hk : 2≤k) (hk3 : k≠3) :
    IsZero ((SimplicialThreeBouquet.{w} n).homology R k) := by
  induction n with
  | zero => exact simplexHomology_isZero R 0 k (by omega)
  | succ n ih =>
    have hs : IsZero ((SSet.boundary.{w} 4 : SSet).homology R k) :=
      simplexBoundary_positiveHomology_isZero R 4 k (by omega) (by omega)
    have hz : IsZero (((SimplicialThreeBouquet.{w} n).homology R k) ⊞
        ((SSet.boundary.{w} 4 : SSet).homology R k)) :=
      (biprod_isZero_iff _ _).mpr ⟨ih,hs⟩
    exact hz.of_iso (simplicialWedgeHomologyIso R
      (simplicialThreeBouquetModel n).point simplicialBoundaryFourPoint k hk)

/-- Genuine ordinary simplicial H3 of the actual bouquet with integer
coefficients; the object is defined by the actual homology functor. -/
noncomputable abbrev integralSimplicialThreeBouquetH3 (n : ℕ) : ModuleCat.{0} ℤ :=
  (SimplicialThreeBouquet.{0} n).homology (ModuleCat.of ℤ ℤ) 3

/-- The ordinary free-module step identifies a biproduct with the next
finite function module. -/
noncomputable def integralFinFunctionSuccIso (n : ℕ) :
    (ModuleCat.of ℤ (Fin n → ℤ)) ⊞ (ModuleCat.of ℤ ℤ) ≅
      ModuleCat.of ℤ (Fin (n+1) → ℤ) := by
  let e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin n → ℤ) :=
    (LinearEquiv.piCongrLeft ℤ (fun _ : Option (Fin n)=>ℤ) (finSuccEquiv n)).trans
      (LinearEquiv.piOptionEquivProd ℤ)
  exact ModuleCat.biprodIsoProd _ _ ≪≫
    ((LinearEquiv.prodComm ℤ (Fin n → ℤ) ℤ).trans e.symm).toModuleIso

/-- Actual ordinary simplicial H3 is a free integer module on exactly n
generators, proved by actual pushout homology and actual boundary H3. -/
noncomputable def simplicialThreeBouquet_integralH3Iso :
    (n : ℕ) → integralSimplicialThreeBouquetH3 n ≅ ModuleCat.of ℤ (Fin n → ℤ) := fun n =>
  match n with
  | 0 => (simplexHomology_isZero (ModuleCat.of ℤ ℤ) 0 3 (by decide)).iso
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Fin 0 → ℤ)))
  | n+1 =>
    simplicialWedgeHomologyIso (ModuleCat.of ℤ ℤ)
      (simplicialThreeBouquetModel n).point simplicialBoundaryFourPoint 3 (by decide) ≪≫
      biprod.mapIso (simplicialThreeBouquet_integralH3Iso n)
        (integralSimplicialBoundaryTopIso 3 (by decide)) ≪≫
      integralFinFunctionSuccIso n

theorem simplicialThreeBouquet_integralH3_rank (n : ℕ) :
    Module.rank ℤ (integralSimplicialThreeBouquetH3 n) = n :=
  (simplicialThreeBouquet_integralH3Iso n).toLinearEquiv.rank_eq.trans
    (by simp)

theorem simplicialThreeBouquet_integralH3_finrank (n : ℕ) :
    Module.finrank ℤ (integralSimplicialThreeBouquetH3 n) = n :=
  (simplicialThreeBouquet_integralH3Iso n).toLinearEquiv.finrank_eq.trans
    (by simp)

/-- The number of copies in these actual simplicial bouquet models is
determined by an actual ordinary H3 isomorphism. -/
theorem simplicialThreeBouquet_count_eq_of_H3Iso {m n : ℕ}
    (e : integralSimplicialThreeBouquetH3 m ≅ integralSimplicialThreeBouquetH3 n) : m=n := by
  have h := e.toLinearEquiv.rank_eq
  rw [simplicialThreeBouquet_integralH3_rank,simplicialThreeBouquet_integralH3_rank] at h
  exact_mod_cast h

theorem simplicialThreeBouquet_count_eq_of_chainHomotopyEquiv {m n : ℕ}
    (e : _root_.HomotopyEquiv
      ((SimplicialThreeBouquet.{0} m).chainComplex (ModuleCat.of ℤ ℤ))
      ((SimplicialThreeBouquet.{0} n).chainComplex (ModuleCat.of ℤ ℤ))) : m=n :=
  simplicialThreeBouquet_count_eq_of_H3Iso (e.toHomologyIso 3)

end DaisyRips
