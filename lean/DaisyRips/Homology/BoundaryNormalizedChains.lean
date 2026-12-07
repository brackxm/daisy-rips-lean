/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe w v u

namespace DaisyRips

/-- Below the top dimension the actual boundary has exactly the same
nondegenerate simplices as the actual standard simplex. -/
noncomputable def boundaryNondegenerateEquiv (n k : ℕ) (hk : k < n) :
    (SSet.boundary.{w} n : SSet).nonDegenerate k ≃
      (Δ[n] : SSet.{w}).nonDegenerate k where
  toFun x := ⟨x.val.val,((SSet.boundary n).mem_nonDegenerate_iff x.val).mp x.property⟩
  invFun x := by
    let y : (SSet.boundary n : SSet) _⦋k⦌ :=
      ⟨x.val,by rw [SSet.boundary_obj_eq_univ k n hk];trivial⟩
    exact ⟨y,((SSet.boundary n).mem_nonDegenerate_iff y).mpr x.property⟩
  left_inv x := by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv x := by apply Subtype.ext;rfl

/-- This is the number of actual normalized basis simplices, obtained by
their existing bijection with subsets of the vertex set. -/
theorem boundaryNondegenerate_natCard (n k : ℕ) (hk : k < n) :
    Nat.card ((SSet.boundary.{w} n : SSet).nonDegenerate k)=
      (n+1).choose (k+1) := by
  rw [Nat.card_congr ((boundaryNondegenerateEquiv n k hk).trans
    SSet.stdSimplex.nonDegenerateEquiv')]
  simp [Nat.card_eq_fintype_card]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

/-- The normalized chain object is the genuine coproduct indexed by its
actual nondegenerate simplices. -/
noncomputable def normalizedChainBasisIso (X : SSet.{w}) (R : C) (k : ℕ) :
    (X.normalizedChainComplex R).X k ≅ ∐ (fun _ : X.nonDegenerate k=>R) :=
  (X.isColimitCofanNormalizedChainComplex R k).coconePointUniqueUpToIso
    (coproductIsCoproduct _)

/-- A map out of actual normalized chains is determined by its values on
the actual nondegenerate simplices. -/
noncomputable def normalizedChainsDesc (X : SSet.{w}) (R : C) (k : ℕ) {T : C}
    (f : ∀ _x : X.nonDegenerate k,R ⟶ T) :
    (X.normalizedChainComplex R).X k ⟶ T :=
  Cofan.IsColimit.desc (X.isColimitCofanNormalizedChainComplex R k) f

@[reassoc (attr := simp)]
theorem normalizedChainsDesc_ι (X : SSet.{w}) (R : C) (k : ℕ) {T : C}
    (f : ∀ _x : X.nonDegenerate k,R ⟶ T) (x : X.nonDegenerate k) :
    X.ιNormalizedChainComplex x.val ≫ normalizedChainsDesc X R k f=f x :=
  Cofan.IsColimit.fac (X.isColimitCofanNormalizedChainComplex R k) f x

/-- The actual normalized top chains of a simplex consist of one copy of
the coefficient object, indexed by its identity simplex. -/
noncomputable def simplexNormalizedTopIso (R : C) (n : ℕ) :
    ((Δ[n] : SSet.{w}).normalizedChainComplex R).X n ≅ R := by
  let t : (Δ[n] : SSet.{w}).nonDegenerate n :=
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌),
      SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate n⟩
  letI : Unique ((Δ[n] : SSet.{w}).nonDegenerate n) :=
    { default := t
      uniq := fun x=>Subtype.ext (by
        simpa only [SSet.stdSimplex.nonDegenerate_top_dim,Set.mem_singleton_iff] using
          x.property) }
  exact normalizedChainBasisIso (Δ[n]) R n ≪≫
    coproductUniqueIso (fun _ : (Δ[n] : SSet.{w}).nonDegenerate n=>R)

/-- There are no normalized boundary chains at or above the omitted top
dimension. This is a statement about the library's actual chain complex. -/
theorem boundaryNormalizedChains_isZero (R : C) (n k : ℕ) (hn : n≤k) :
    IsZero (((SSet.boundary.{w} n : SSet).normalizedChainComplex R).X k) :=
  (SSet.boundary n : SSet).isZero_normalizedChainComplex_X_of_hasDimensionLT R k n hn


/-- The inverse to the actual normalized boundary inclusion below top
is defined on each genuine nondegenerate simplex by its boundary lift. -/
noncomputable def boundaryNormalizedInclusionInverse (R : C) (n k : ℕ) (hk : k < n) :
    ((Δ[n] : SSet.{w}).normalizedChainComplex R).X k ⟶
      ((SSet.boundary n : SSet).normalizedChainComplex R).X k :=
  normalizedChainsDesc (Δ[n]) R k (fun x=>
    (SSet.boundary n : SSet).ιNormalizedChainComplex
      ((boundaryNondegenerateEquiv n k hk).symm x).val)

/-- The morphism in this isomorphism is exactly the component of the
library's actual normalized chain map of the boundary inclusion. -/
noncomputable def boundaryNormalizedInclusionIso (R : C) (n k : ℕ) (hk : k < n) :
    ((SSet.boundary.{w} n : SSet).normalizedChainComplex R).X k ≅
      ((Δ[n] : SSet.{w}).normalizedChainComplex R).X k where
  hom := (SSet.normalizedChainComplexMap (SSet.boundary n).ι R).f k
  inv := boundaryNormalizedInclusionInverse R n k hk
  hom_inv_id := by
    apply SSet.normalizedChainComplex_hom_ext
    intro x hx
    rw [←Category.assoc,SSet.ι_normalizedChainComplexMap_f,Category.comp_id]
    have h := normalizedChainsDesc_ι (Δ[n]) R k
      (fun z=>(SSet.boundary n : SSet).ιNormalizedChainComplex
        ((boundaryNondegenerateEquiv n k hk).symm z).val)
      ((boundaryNondegenerateEquiv n k hk) ⟨x,hx⟩)
    have hmap : ((boundaryNondegenerateEquiv n k hk) ⟨x,hx⟩).val=
        (SSet.boundary n).ι.app (op ⦋k⦌) x := rfl
    simp only [Equiv.symm_apply_apply] at h
    rw [hmap] at h
    simpa only [boundaryNormalizedInclusionInverse] using h
  inv_hom_id := by
    apply SSet.normalizedChainComplex_hom_ext
    intro x hx
    rw [←Category.assoc]
    have h := normalizedChainsDesc_ι (Δ[n]) R k
      (fun z=>(SSet.boundary n : SSet).ιNormalizedChainComplex
        ((boundaryNondegenerateEquiv n k hk).symm z).val) ⟨x,hx⟩
    change (Δ[n] : SSet).ιNormalizedChainComplex x ≫
      boundaryNormalizedInclusionInverse R n k hk=_ at h
    rw [h,SSet.ι_normalizedChainComplexMap_f,Category.comp_id]
    rfl

@[simp] theorem boundaryNormalizedInclusionIso_hom (R : C) (n k : ℕ) (hk : k < n) :
    (boundaryNormalizedInclusionIso R n k hk).hom=
      (SSet.normalizedChainComplexMap (SSet.boundary n).ι R).f k := rfl

end DaisyRips
