/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.Candidate

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Fixing a rank-one point, the other rank-one points are partitioned by
the rank-two flats through it. This includes every two-point line. -/
theorem matroidOtherPointsOnLine_sum {α : Type*} [Fintype α] (N : Matroid α)
    (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) (w : Finset α → ℚ) :
    (∑ H ∈ (matroidRankFlatFinsets N 2).filter (fun H => P ∈ matroidPointsOnLine N H),
        ∑ Q ∈ (matroidPointsOnLine N H).erase P, w Q) =
      ∑ Q ∈ (matroidRankFlatFinsets N 1).erase P, w Q := by
  let L := (matroidRankFlatFinsets N 2).filter (fun H => P ∈ matroidPointsOnLine N H)
  let e := fun H => (matroidPointsOnLine N H).erase P
  have hdis : (↑L : Set (Finset α)).PairwiseDisjoint e := by
    intro H hH K hK hHK
    have hH' := Finset.mem_filter.mp (show H ∈ L from hH)
    have hK' := Finset.mem_filter.mp (show K ∈ L from hK)
    apply Finset.disjoint_left.mpr
    intro Q hQH hQK
    obtain ⟨hQP, hQH⟩ := Finset.mem_erase.mp hQH
    have hQK := (Finset.mem_erase.mp hQK).2
    obtain ⟨J, _, huniq⟩ := matroidDistinctRankOneFlats_unique_line N P Q hP
      (matroidPointsOnLine_subset N H hQH) hQP.symm
    exact hHK ((huniq H ⟨hH'.1, (Finset.mem_filter.mp hH'.2).2,
      (Finset.mem_filter.mp hQH).2⟩).trans
      (huniq K ⟨hK'.1, (Finset.mem_filter.mp hK'.2).2,
        (Finset.mem_filter.mp hQK).2⟩).symm)
  have hu : L.biUnion e = (matroidRankFlatFinsets N 1).erase P := by
    ext Q
    constructor
    · intro h
      obtain ⟨H, _, hQ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hQ
      exact Finset.mem_erase.mpr ⟨hn, matroidPointsOnLine_subset N H hm⟩
    · intro h
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp h
      obtain ⟨H, hH, _⟩ := matroidDistinctRankOneFlats_unique_line N P Q hP hm hn.symm
      exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr
        ⟨hH.1, Finset.mem_filter.mpr ⟨hP, hH.2.1⟩⟩,
        Finset.mem_erase.mpr ⟨hn, Finset.mem_filter.mpr ⟨hm, hH.2.2⟩⟩⟩
  change (∑ H ∈ L, ∑ Q ∈ e H, w Q) = _
  rw [← Finset.sum_biUnion hdis, hu]

/-- The global ordered incidence sum collapses to one term per class.
The line factor is the total weight of the other points on that line. -/
theorem matroidLineOtherWeight_sum {α : Type*} [Fintype α] (N : Matroid α)
    (a k : Finset α → ℚ) :
    (∑ H ∈ matroidRankFlatFinsets N 2, ∑ P ∈ matroidPointsOnLine N H,
      (∑ Q ∈ (matroidPointsOnLine N H).erase P, a Q) * k P) =
      ∑ P ∈ matroidRankFlatFinsets N 1,
        ((∑ Q ∈ matroidRankFlatFinsets N 1, a Q) - a P) * k P := by
  let f := fun H P => (∑ Q ∈ (matroidPointsOnLine N H).erase P, a Q) * k P
  have hfilter (H : Finset α) :
      matroidPointsOnLine N H =
        (matroidRankFlatFinsets N 1).filter (fun P => P ∈ matroidPointsOnLine N H) :=
    (matroidPointsOnLine_inter N H).symm.trans Finset.filter_mem_eq_inter.symm
  change (∑ H ∈ matroidRankFlatFinsets N 2, ∑ P ∈ matroidPointsOnLine N H, f H P) = _
  have hf : (∑ H ∈ matroidRankFlatFinsets N 2, ∑ P ∈ matroidPointsOnLine N H, f H P) =
      ∑ H ∈ matroidRankFlatFinsets N 2, ∑ P ∈ matroidRankFlatFinsets N 1,
        if P ∈ matroidPointsOnLine N H then f H P else 0 := by
    apply Finset.sum_congr rfl
    intro H _
    conv_lhs => rw [hfilter H, Finset.sum_filter]
  rw [hf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [← Finset.sum_filter]
  simp only [f, ← Finset.sum_mul]
  rw [matroidOtherPointsOnLine_sum N P hP a]
  congr 1
  exact Finset.sum_erase_eq_sub hP

/-- The unnormalized cap potential `V` before its linear correction,
with the factor `2^ell / 24` retained. -/
def corankThreeUniformV (n ell A z : ℕ) : ℚ :=
  matroidPointDifference n ell z -
  (2 : ℚ)^ell * ((n-ell-A-1).choose 3 : ℚ) * ((2 : ℚ)^z - 1)

def corankThreeUniformJ (n ell A z : ℕ) : ℚ :=
  corankThreeUniformV n ell A z - (z : ℚ) / A * corankThreeUniformV n ell A A

/-- The expression obtained by charging each point on a line against the
total weight of the other points. -/
def corankThreeUniformLinePotential {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) : ℚ :=
  ∑ i ∈ S, ((∑ j ∈ S, (a j : ℚ)) - (a i : ℚ)) *
    (corankThreeUniformJ n ell A (a i) / (A - (a i : ℚ)))

/-- Exact proper-line deficit, before any price corrections. -/
theorem corankThreeUniform_line_defect {ι : Type*}
    (n ell A s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = s) (hA : 0 < A) (ha : ∀ i ∈ S, a i < A) :
    matroidWeightedLineValue n ell S a - corankThreeUniformLinePotential n ell A S a =
      (corankThreeUniformV n ell A A / A) *
        (∑ i ∈ S, (a i : ℚ) * ((s : ℚ) - a i) / ((A : ℚ) - a i)) -
        corankThreeUniformV n ell A s +
      ((A : ℚ) - s) * (∑ i ∈ S, corankThreeUniformV n ell A (a i) / ((A : ℚ) - a i)) +
      (2 : ℚ)^ell * (((n-ell-s-1).choose 3 : ℚ) - ((n-ell-A-1).choose 3 : ℚ)) *
        ((2 : ℚ)^s - 1 - ∑ i ∈ S, ((2 : ℚ)^(a i) - 1)) := by
  let V := corankThreeUniformV n ell A
  let C : ℚ := (2 : ℚ)^ell * ((n-ell-A-1).choose 3 : ℚ)
  have hbeaut (z : ℕ) :
      matroidPointDifference n ell z = V z + C * ((2 : ℚ)^z - 1) := by
    simp only [V, C, corankThreeUniformV]
    ring
  have hsum : (∑ i ∈ S, (a i : ℚ)) = (s : ℚ) := by exact_mod_cast hs
  have hpot : corankThreeUniformLinePotential n ell A S a =
      ∑ i ∈ S, ((s : ℚ) - a i) *
        ((V (a i) - (a i : ℚ) / A * V A) / ((A : ℚ) - a i)) := by
    unfold corankThreeUniformLinePotential
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsum]
    rfl
  have hi : (∑ i ∈ S, V (a i)) - corankThreeUniformLinePotential n ell A S a =
      (V A / A) * (∑ i ∈ S, (a i : ℚ) * ((s : ℚ) - a i) / ((A : ℚ) - a i)) +
      ((A : ℚ) - s) * (∑ i ∈ S, V (a i) / ((A : ℚ) - a i)) := by
    rw [hpot]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have hd : (A : ℚ) - a i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ha i hi).ne')
    field_simp
    ring
  unfold matroidWeightedLineValue
  rw [hs]
  simp only [hbeaut, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [C, V] at hi ⊢
  linarith only [hi]

/-- Full-mass lines give equality in the actual, unpriced potential. -/
theorem corankThreeUniform_full_mass {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = A) (hA : 0 < A) (ha : ∀ i ∈ S, a i < A) :
    matroidWeightedLineValue n ell S a = corankThreeUniformLinePotential n ell A S a := by
  have hh := corankThreeUniform_line_defect n ell A A S a hs hA ha
  have he : (∑ i ∈ S, (a i : ℚ) * ((A : ℚ) - a i) / ((A : ℚ) - a i)) = (A : ℚ) := by
    rw [← Nat.cast_id A]
    push_cast
    trans ∑ i ∈ S, (a i : ℚ)
    · apply Finset.sum_congr rfl
      intro i hi
      exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr (by exact_mod_cast (ha i hi).ne'))
    · exact_mod_cast hs
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [he, div_mul_cancel₀ _ hA'] at hh
  simpa using sub_eq_zero.mp (by simpa using hh)

theorem matroidUniformLinePotential_sum {α : Type*} [Fintype α] (N : Matroid α)
    (n ell A : ℕ) (a : Finset α → ℕ) :
    (∑ H ∈ matroidRankFlatFinsets N 2, corankThreeUniformLinePotential n ell A
      (matroidPointsOnLine N H) a) =
    ∑ P ∈ matroidRankFlatFinsets N 1,
      ((∑ Q ∈ matroidRankFlatFinsets N 1, (a Q : ℚ)) - (a P : ℚ)) *
        (corankThreeUniformJ n ell A (a P) / ((A : ℚ) - a P)) := by
  let k := fun P => corankThreeUniformJ n ell A (a P) / ((A : ℚ) - a P)
  calc
    _ = ∑ H ∈ matroidRankFlatFinsets N 2, ∑ P ∈ matroidPointsOnLine N H,
        (∑ Q ∈ (matroidPointsOnLine N H).erase P, (a Q : ℚ)) * k P := by
      apply Finset.sum_congr rfl
      intro H _
      unfold corankThreeUniformLinePotential
      apply Finset.sum_congr rfl
      intro P hP
      rw [Finset.sum_erase_eq_sub hP]
    _ = _ := matroidLineOtherWeight_sum N (fun P => (a P : ℚ)) k

/-- The uniform line inequality, when available on every actual line,
gives the uniform lower bound for the class. No pair prices are assumed. -/
theorem matroidSphereCount_corankThree_uniform_class_lower {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) (A : ℕ)
    (hlocal : ∀ H ∈ matroidRankFlatFinsets M✶ 2,
      corankThreeUniformLinePotential M.E.toFinset.card M✶.loops.toFinset.card A
        (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card) ≤
      matroidWeightedLineValue M.E.toFinset.card M✶.loops.toFinset.card
        (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card)) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    let U := matroidRankFlatFinsets M✶ 1
    matroidBooleanBeta n - matroidFlatContribution n ell -
      (∑ P ∈ U, matroidPointDifference n ell (a P)) +
      (∑ P ∈ U, (((n - ell : ℕ) : ℚ) - (a P : ℚ)) *
        (corankThreeUniformJ n ell A (a P) / ((A : ℚ) - a P))) ≤
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  dsimp only
  rw [matroidSphereCount_dual_rank_three_line_values M hr]
  apply add_le_add_right
  have hs := Finset.sum_le_sum hlocal
  rw [matroidUniformLinePotential_sum] at hs
  have hm := matroidParallelClassSizeParts_sum M✶
  change (∑ P ∈ matroidRankFlatFinsets M✶ 1, (matroidParallelClassOfFlat M✶ P).card) = _ at hm
  rw [Matroid.dual_ground] at hm
  have hmr : (∑ P ∈ matroidRankFlatFinsets M✶ 1, ((matroidParallelClassOfFlat M✶ P).card : ℚ)) =
      ((M.E.toFinset.card - M✶.loops.toFinset.card : ℕ) : ℚ) := by exact_mod_cast hm
  rwa [hmr] at hs

end
end DaisyRips
