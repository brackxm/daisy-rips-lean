/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.Shared.WeightedLineCosts

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

def weightedSingletonCount {ι : Type*} (U : Finset ι) (a : ι → ℕ) : ℕ :=
  (U.filter (fun P => a P = 1)).card

def weightedDoubleCount {ι : Type*} (U : Finset ι) (a : ι → ℕ) : ℕ :=
  (U.filter (fun P => a P = 2)).card

/-- Positive mass and cap four leave exactly the three long-line patterns.
This is a classification theorem, not an incidence hypothesis. -/
theorem weightedLineCapFour_profile {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ)
    (hpos : ∀ P ∈ U, 1 ≤ a P) (hcard : 2 ≤ U.card) (hmass : (∑ P ∈ U, a P) ≤ 4) :
    (U.card = 2 ∧ matroidWeightedLineDelta n ell U a = 0) ∨
    (weightedSingletonCount U a = 3 ∧ weightedDoubleCount U a = 0 ∧
      matroidWeightedLineDelta n ell U a = weightedLineDelta111 n ell) ∨
    (weightedSingletonCount U a = 2 ∧ weightedDoubleCount U a = 1 ∧
      matroidWeightedLineDelta n ell U a = weightedLineDelta211 n ell) ∨
    (weightedSingletonCount U a = 4 ∧ weightedDoubleCount U a = 0 ∧
      matroidWeightedLineDelta n ell U a = weightedLineDelta1111 n ell) := by
  have hcs : U.card ≤ ∑ P ∈ U, a P := by
    simpa using Finset.card_nsmul_le_sum U a 1 hpos
  have hc : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
  rcases hc with hc | hc | hc
  · exact Or.inl ⟨hc, matroidWeightedLineDelta_pair n ell U a hc⟩
  · by_cases hd : ∃ x ∈ U, a x = 2
    · obtain ⟨x, hx, hax⟩ := hd
      have hec : (U.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hc]
      obtain ⟨y,z,hyz,he⟩ := Finset.card_eq_two.mp hec
      have hy : y ∈ U.erase x := he.symm ▸ (by simp : y ∈ ({y,z} : Finset ι))
      have hz : z ∈ U.erase x := he.symm ▸ (by simp : z ∈ ({y,z} : Finset ι))
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hxz : x ≠ z := (Finset.mem_erase.mp hz).1.symm
      have hu : U = {x,y,z} := by rw [← Finset.insert_erase hx, he]
      have hays := hpos y (Finset.mem_of_mem_erase hy)
      have hazs := hpos z (Finset.mem_of_mem_erase hz)
      have hs : a x+a y+a z ≤ 4 := by
        simpa [hu, hxy,hxz,hyz, Nat.add_assoc] using hmass
      have hay : a y = 1 := by omega
      have haz : a z = 1 := by omega
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
      · simp [weightedSingletonCount,hu,Finset.filter_insert,Finset.filter_singleton,hax,hay,haz,hyz]
      · simp [weightedDoubleCount,hu,Finset.filter_insert,Finset.filter_singleton,hax,hay,haz]
      · rw [hu]
        exact matroidWeightedLineDelta_211 n ell x y z hxy hxz hyz a hax hay haz
    · have hone : ∀ x ∈ U, a x = 1 := by
        intro x hx
        have hpx := hpos x hx
        have her : (U.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx,hc]
        have hs : 2 ≤ ∑ y ∈ U.erase x, a y := by
          have hh := Finset.card_nsmul_le_sum (U.erase x) a 1
            (fun y hy => hpos y (Finset.mem_of_mem_erase hy))
          simpa [her] using hh
        have he := Finset.sum_erase_add U a hx
        have hne : a x ≠ 2 := fun ha => hd ⟨x,hx,ha⟩
        omega
      obtain ⟨x,y,z,hxy,hxz,hyz,hu⟩ := Finset.card_eq_three.mp hc
      have hax := hone x (by simp [hu])
      have hay := hone y (by simp [hu])
      have haz := hone z (by simp [hu])
      refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · simp [weightedSingletonCount,hu,Finset.filter_insert,Finset.filter_singleton,hax,hay,haz,hxy,hxz,hyz]
      · simp [weightedDoubleCount,hu,Finset.filter_insert,Finset.filter_singleton,hax,hay,haz]
      · rw [hu]
        exact matroidWeightedLineDelta_111 n ell x y z hxy hxz hyz a hax hay haz
  · have hone : ∀ x ∈ U, a x = 1 := by
      intro x hx
      have hpx := hpos x hx
      have her : (U.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx,hc]
      have hs : 3 ≤ ∑ y ∈ U.erase x, a y := by
        have hh := Finset.card_nsmul_le_sum (U.erase x) a 1
          (fun y hy => hpos y (Finset.mem_of_mem_erase hy))
        simpa [her] using hh
      have he := Finset.sum_erase_add U a hx
      omega
    obtain ⟨w,x,y,z,hwx,hwy,hwz,hxy,hxz,hyz,hu⟩ := Finset.card_eq_four.mp hc
    have haw := hone w (by simp [hu])
    have hax := hone x (by simp [hu])
    have hay := hone y (by simp [hu])
    have haz := hone z (by simp [hu])
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
    · simp [weightedSingletonCount,hu,Finset.filter_insert,Finset.filter_singleton,haw,hax,hay,haz,hwx,hwy,hwz,hxy,hxz,hyz]
    · simp [weightedDoubleCount,hu,Finset.filter_insert,Finset.filter_singleton,haw,hax,hay,haz]
    · rw [hu]
      exact matroidWeightedLineDelta_1111 n ell w x y z hwx hwy hwz hxy hxz hyz a haw hax hay haz

/-- Local cap-four comparisons retain unused pair capacity with the correct
sign. Only positive weights, actual mass cap, and m>=8 are assumed. -/
theorem weightedLineCapFour_local_comparisons {ι : Type*} [DecidableEq ι]
    (n ell : ℕ) (U : Finset ι) (a : ι → ℕ)
    (hn : ell+8 ≤ n) (hpos : ∀ P ∈ U, 1 ≤ a P)
    (hcard : 2 ≤ U.card) (hmass : (∑ P ∈ U, a P) ≤ 4) :
    let delta := matroidWeightedLineDelta n ell U a
    let c := weightedLineDelta1111 n ell
    let q := c - 6*weightedLineDelta211 n ell
    let p := weightedSingletonCount U a
    let d := weightedDoubleCount U a
    delta ≤ 0 ∧ (3 ≤ U.card → delta < 0) ∧
      c/6*(p.choose 2 : ℚ) - q/12*(p:ℚ)*d ≤ delta ∧
      (c-q)/6*(p.choose 2 : ℚ) ≤ delta := by
  dsimp only
  obtain ⟨hc,ha,hb⟩ := weightedLineCapFour_cost_comparisons n ell hn
  have hq : 0 < weightedLineDelta1111 n ell - 6*weightedLineDelta211 n ell := by linarith
  have hneg : weightedLineDelta111 n ell < 0 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hn
    have he : n=ell+u+8 := by omega
    rw [he]
    exact weightedLineDelta111_neg ell u
  rcases weightedLineCapFour_profile n ell U a hpos hcard hmass with
    ⟨he,hdelta⟩ | ⟨hp,hd,hdelta⟩ | ⟨hp,hd,hdelta⟩ | ⟨hp,hd,hdelta⟩
  · rw [hdelta]
    have hs : 0 ≤ ((weightedSingletonCount U a).choose 2 : ℚ) := Nat.cast_nonneg _
    have hp : 0 ≤ (weightedSingletonCount U a : ℚ) := Nat.cast_nonneg _
    have hd : 0 ≤ (weightedDoubleCount U a : ℚ) := Nat.cast_nonneg _
    have hfirst : weightedLineDelta1111 n ell/6 *
        ((weightedSingletonCount U a).choose 2 : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs
    have hsecond : 0 ≤ (weightedLineDelta1111 n ell - 6*weightedLineDelta211 n ell)/12 *
        (weightedSingletonCount U a : ℚ) * weightedDoubleCount U a := by positivity
    have hthird : (weightedLineDelta1111 n ell -
        (weightedLineDelta1111 n ell - 6*weightedLineDelta211 n ell))/6 *
        ((weightedSingletonCount U a).choose 2 : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs
    exact ⟨le_rfl, fun h => by omega, by linarith, hthird⟩
  · simp only [hp,hd,hdelta]
    refine ⟨le_of_lt hneg, fun _ => hneg, ?_, ?_⟩
    all_goals (norm_num [Nat.choose]; linarith)
  · simp only [hp,hd,hdelta]
    refine ⟨by linarith, fun _ => by linarith, ?_, ?_⟩
    · norm_num [Nat.choose]
      linarith
    · norm_num [Nat.choose]
  · simp only [hp,hd,hdelta]
    refine ⟨le_of_lt hc, fun _ => hc, ?_, ?_⟩
    · norm_num [Nat.choose]
    · norm_num [Nat.choose]
      linarith

/-- Every actual rank-two flat has at least two actual class-points. -/
theorem matroidPointsOnLine_card_ge_two {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) (hH : H ∈ matroidRankFlatFinsets N 2) :
    2 ≤ (matroidPointsOnLine N H).card := by
  obtain ⟨hHf,hHr⟩ := (mem_matroidRankFlatFinsets N 2 H).mp hH
  have hmass := matroidFlat_card_eq_loops_add_parallelClasses N H hHf
  change H.card = N.loops.toFinset.card +
    ∑ P ∈ matroidPointsOnLine N H, (matroidParallelClassOfFlat N P).card at hmass
  by_contra hn
  have hc : (matroidPointsOnLine N H).card = 0 ∨ (matroidPointsOnLine N H).card = 1 := by omega
  rcases hc with hc | hc
  · have he := Finset.card_eq_zero.mp hc
    rw [he, Finset.sum_empty, add_zero] at hmass
    have hLH := matroidFlat_loopsFinset_subset N H hHf
    have hEq : H = N.loops.toFinset :=
      (Finset.eq_of_subset_of_card_le hLH (by omega)).symm
    rw [hEq, matroidLoopsFinset_rank] at hHr
    omega
  · obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hc
    have hPin : P ∈ matroidPointsOnLine N H := by rw [hP]; simp
    have hPr := matroidPointsOnLine_subset N H hPin
    obtain ⟨hPf,hPrank⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hPr
    have hPH : P ⊆ H := (Finset.mem_filter.mp hPin).2
    rw [hP, Finset.sum_singleton] at hmass
    have hpc := matroidFlat_card_eq_loops_add_nonloop_part N P hPf
    have he : P = H := Finset.eq_of_subset_of_card_le hPH (by omega)
    rw [he,hHr] at hPrank
    omega

/-- Class weights are positive because rank-one flats contain nonloops. -/
theorem matroidParallelClass_card_pos {α : Type*} [Fintype α]
    (N : Matroid α) (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
    1 ≤ (matroidParallelClassOfFlat N P).card := by
  obtain ⟨hPf,hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
  exact (Finset.card_pos.mpr (matroidRankOneFlat_parallelClass_nonempty N P hPf hPr))

end
end DaisyRips
