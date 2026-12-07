/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.WeightedLineComparison
import DaisyRips.Matroid.PartitionQOptimization

open Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

/-- Actual value of a two-point line of class masses a,b. -/
def weightedPointPairValue (n ell a b : ℕ) : ℚ :=
  matroidPointDifference n ell a + matroidPointDifference n ell b -
    matroidPointDifference n ell (a+b) +
    (2:ℚ)^ell * ((2:ℚ)^a-1)*((2:ℚ)^b-1)*((n-ell-a-b-1).choose 3:ℚ)

theorem weightedPointPairValue_symm (n ell a b : ℕ) :
    weightedPointPairValue n ell a b = weightedPointPairValue n ell b a := by
  simp only [weightedPointPairValue, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm]
  ring

theorem matroidWeightedLineValue_pair {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (x y : ι) (hxy : x ≠ y) (a : ι → ℕ) :
    matroidWeightedLineValue n ell {x,y} a = weightedPointPairValue n ell (a x) (a y) := by
  simp [matroidWeightedLineValue,weightedPointPairValue,hxy,pow_add,Nat.sub_sub,Nat.add_assoc]
  ring_nf
  simp

private theorem pair_eq_pair {ι : Type*} [DecidableEq ι] (a b c d : ι) :
    ({a,b} : Finset ι) = {c,d} ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h
    have ha : a ∈ ({c,d} : Finset ι) := by rw [←h]; simp
    have hb : b ∈ ({c,d} : Finset ι) := by rw [←h]; simp
    have hc : c ∈ ({a,b} : Finset ι) := by rw [h]; simp
    have hd : d ∈ ({a,b} : Finset ι) := by rw [h]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc hd
    aesop
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

/-- Ordered distinct pairs double each unordered pair, including arbitrary
symmetric rational weights. No pair-count premise is supplied. -/
theorem finset_pair_sum_twice {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (w : Finset ι → ℚ) :
    2*(∑ T ∈ U.powersetCard 2,w T) =
      ∑ P ∈ (U ×ˢ U).filter (fun P => P.1 ≠ P.2), w {P.1,P.2} := by
  let S := (U ×ˢ U).filter (fun P => P.1 ≠ P.2)
  have hm : ∀ P ∈ S, ({P.1,P.2}:Finset ι) ∈ U.powersetCard 2 := by
    intro P hP
    obtain ⟨hp,hne⟩ := Finset.mem_filter.mp hP
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact h1
      · exact (Finset.mem_singleton.mp hx) ▸ h2,by simp [hne]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hT
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hc
  have hx := hsub (by simp : x ∈ ({x,y}:Finset ι))
  have hy := hsub (by simp : y ∈ ({x,y}:Finset ι))
  have hf : S.filter (fun P => ({P.1,P.2}:Finset ι)={x,y}) = {(x,y),(y,x)} := by
    ext P
    rcases P with ⟨a,b⟩
    simp only [S,Finset.mem_filter,Finset.mem_product,pair_eq_pair,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h⟩
      exact h
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [hx,hy,hxy,Ne.symm hxy]
  rw [hf]
  simp [hxy,Finset.pair_comm y x]
  ring

def weightedTypeCount {ι : Type*} (U : Finset ι) (a : ι → ℕ) (j : ℕ) : ℕ :=
  (U.filter (fun x => a x=j)).card

theorem finset_sum_three_types {ι : Type*} (U : Finset ι) (a : ι → ℕ)
    (ha : ∀ x∈U, 1 ≤ a x ∧ a x ≤ 3) (f : ℕ → ℚ) :
    (∑ x∈U, f (a x)) = (weightedTypeCount U a 1:ℚ)*f 1+
      (weightedTypeCount U a 2:ℚ)*f 2+(weightedTypeCount U a 3:ℚ)*f 3 := by
  have hfun x (hx : x∈U) : f (a x) =
      (if a x=1 then f 1 else 0)+(if a x=2 then f 2 else 0)+(if a x=3 then f 3 else 0) := by
    obtain ⟨hp,hu⟩ := ha x hx
    have he : a x=1 ∨ a x=2 ∨ a x=3 := by omega
    rcases he with he|he|he <;> simp [he]
  rw [Finset.sum_congr rfl hfun]
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,weightedTypeCount]

/-- Closed pair-value sum in terms of actual type counts, derived by
unordered-pair doubling and two finite type-sum reindexings. -/
theorem weightedPairValue_sum_three_types {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ)
    (ha : ∀ x∈U, 1 ≤ a x ∧ a x ≤ 3) :
    let p := (weightedTypeCount U a 1:ℚ)
    let d := (weightedTypeCount U a 2:ℚ)
    let t := (weightedTypeCount U a 3:ℚ)
    (∑ T∈U.powersetCard 2,matroidWeightedLineValue n ell T a) =
      p*(p-1)/2*weightedPointPairValue n ell 1 1 +
      d*(d-1)/2*weightedPointPairValue n ell 2 2 +
      t*(t-1)/2*weightedPointPairValue n ell 3 3 +
      p*d*weightedPointPairValue n ell 1 2 +
      p*t*weightedPointPairValue n ell 1 3 +
      d*t*weightedPointPairValue n ell 2 3 := by
  dsimp only
  have he := finset_pair_sum_twice U (fun T => matroidWeightedLineValue n ell T a)
  have hpair : (∑ P∈(U ×ˢ U).filter (fun P => P.1 ≠ P.2),
      matroidWeightedLineValue n ell {P.1,P.2} a) =
      ∑ P∈(U ×ˢ U).filter (fun P => P.1 ≠ P.2),weightedPointPairValue n ell (a P.1) (a P.2) := by
    apply Finset.sum_congr rfl
    intro P hP
    exact matroidWeightedLineValue_pair n ell _ _ (Finset.mem_filter.mp hP).2 a
  rw [hpair] at he
  have hoff : (∑ P∈(U ×ˢ U).filter (fun P => P.1 ≠ P.2),weightedPointPairValue n ell (a P.1) (a P.2)) =
      (∑ x∈U,∑ y∈U,weightedPointPairValue n ell (a x) (a y))-
        ∑ x∈U,weightedPointPairValue n ell (a x) (a x) := by
    rw [Finset.sum_filter,Finset.sum_product]
    have h x (hx : x∈U) :
        (∑ y∈U,if x≠y then weightedPointPairValue n ell (a x) (a y) else 0) =
          (∑ y∈U,weightedPointPairValue n ell (a x) (a y))-weightedPointPairValue n ell (a x) (a x) := by
      have hf : U.filter (fun y => x≠y) = U.erase x := by ext y; simp [ne_comm,and_comm]
      rw [←Finset.sum_filter,hf]
      exact (eq_sub_iff_add_eq.mpr (Finset.sum_erase_add U (fun y => weightedPointPairValue n ell (a x) (a y)) hx))
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl h
  rw [hoff] at he
  have hrows : (∑ x∈U,∑ y∈U,weightedPointPairValue n ell (a x) (a y)) =
      ∑ x∈U, ((weightedTypeCount U a 1:ℚ)*weightedPointPairValue n ell (a x) 1+
        (weightedTypeCount U a 2:ℚ)*weightedPointPairValue n ell (a x) 2+
        (weightedTypeCount U a 3:ℚ)*weightedPointPairValue n ell (a x) 3) :=
    Finset.sum_congr rfl (fun x hx => finset_sum_three_types U a ha _)
  rw [hrows] at he
  have ho := finset_sum_three_types U a ha (fun k =>
    (weightedTypeCount U a 1:ℚ)*weightedPointPairValue n ell k 1+
    (weightedTypeCount U a 2:ℚ)*weightedPointPairValue n ell k 2+
    (weightedTypeCount U a 3:ℚ)*weightedPointPairValue n ell k 3)
  have hd := finset_sum_three_types U a ha (fun k => weightedPointPairValue n ell k k)
  rw [ho,hd] at he
  simp only [weightedPointPairValue_symm n ell 2 1,weightedPointPairValue_symm n ell 3 1,
    weightedPointPairValue_symm n ell 3 2] at he
  linarith

end
end DaisyRips
