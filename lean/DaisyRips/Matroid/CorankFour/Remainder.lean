/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFour.Incidence

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem matroidStep_le_of_le (u : ℕ → ℚ) (B : ℕ)
    (hu : ∀ z, z + 1 ≤ B → u z ≤ u (z+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ B) : u i ≤ u j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst i
      exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hu j hj)

/-- Nonnegative second unit differences on an initial grid imply
superadditivity for a function vanishing at zero. -/
theorem matroidDiscreteConvex_superadditive (v : ℕ → ℚ) (B : ℕ) (h₀ : v 0 = 0)
    (hΔ : ∀ z, z+2 ≤ B → 0 ≤ v (z+2)-2*v (z+1)+v z)
    (a b : ℕ) (hab : a+b ≤ B) : v a + v b ≤ v (a+b) := by
  let d := fun z => v (z+1)-v z
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j+1 ≤ B) : d i ≤ d j := by
    apply matroidStep_le_of_le d (B-1) _ hij (by omega)
    intro z hz
    have h := hΔ z (by omega)
    dsimp only [d]
    linarith
  induction b with
  | zero => simp only [h₀,add_zero,le_refl]
  | succ b ih =>
    have h := ih (by omega)
    have hstep := hm b (a+b) (by omega) (by omega)
    dsimp only [d] at hstep
    simp only [Nat.add_succ]
    linarith

/-- A finite sum is bounded by its value at the total mass. -/
theorem matroidDiscreteConvex_sum {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    (v : ℕ → ℚ) (B : ℕ) (h₀ : v 0 = 0)
    (hΔ : ∀ z, z+2 ≤ B → 0 ≤ v (z+2)-2*v (z+1)+v z)
    (hS : (∑ i ∈ S, a i) ≤ B) :
    (∑ i ∈ S, v (a i)) ≤ v (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => simp [h₀]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi] at hS
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hm := ih (by omega)
    exact (add_le_add le_rfl hm).trans
      (matroidDiscreteConvex_superadditive v B h₀ hΔ _ _ hS)

/-- The finite increment by a fixed positive mass is convex if the third
unit differences of the original function are nonnegative. -/
theorem matroidDiscreteConvex_shiftDelta (v : ℕ → ℚ) (B a : ℕ)
    (ha : a ≤ B)
    (hΔ : ∀ z, z+3 ≤ B → 0 ≤ v (z+3)-3*v (z+2)+3*v (z+1)-v z) :
    ∀ z, z+2 ≤ B-a →
      let φ := fun t => v (a+t)-v t-v a
      0 ≤ φ (z+2)-2*φ (z+1)+φ z := by
  intro z hz
  let d := fun t => v (t+2)-2*v (t+1)+v t
  have hm : d z ≤ d (a+z) := by
    apply matroidStep_le_of_le d (B-2) _ (by omega) (by omega)
    intro t ht
    have h := hΔ t (by omega)
    dsimp only [d]
    rw [show t+1+2=t+3 by omega]
    linarith
  dsimp only [d] at hm
  dsimp only
  rw [← Nat.add_assoc,← Nat.add_assoc]
  linarith

/-- Actual line remainder from second differences on its mass grid. -/
theorem matroidRankTwoValue_nonneg_of_delta_two {α : Type*} [Fintype α]
    (N : Matroid α) (L : Finset α) (hL : L ∈ matroidRankFlatFinsets N 2)
    (v : ℕ → ℚ) (hv0 : v 0 = 0)
    (hΔ : ∀ z, z+2 ≤ matroidNonloopMass N L →
      0 ≤ v (z+2)-2*v (z+1)+v z) :
    0 ≤ matroidRankTwoValue N v L := by
  have hmass := matroidNonloopMass_eq_sum_points N L
    ((mem_matroidRankFlatFinsets N 2 L).mp hL).1
  unfold matroidRankTwoValue matroidRankOneValue
  apply sub_nonneg.mpr
  exact (matroidDiscreteConvex_sum (matroidFlatsBelow N 1 L) (matroidNonloopMass N) v
    (matroidNonloopMass N L) hv0 hΔ hmass.symm.le).trans (by rw [hmass])

/-- Within a finite pair-cover geometry, subtracting the actual line
cost and point cost from the ambient cost leaves a nonnegative residual
when the third unit differences are nonnegative. The proof inserts one
point at a time and partitions the other points among lines through it. -/
private theorem matroidPlaneRemainder_of_pair_cover {ι κ : Type*}
    (U : Finset ι) (T : Finset κ) (a : ι → ℕ) (inside : κ → ι → Prop)
    [∀ L i, Decidable (inside L i)] (cover : ι → ι → κ)
    (hcover : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      cover x y ∈ T ∧ ∀ L ∈ T, inside L x ∧ inside L y ↔ cover x y = L)
    (v : ℕ → ℚ) (B : ℕ) (hU : (∑ i ∈ U, a i) ≤ B) (hv0 : v 0 = 0)
    (hΔ : ∀ z, z+3 ≤ B → 0 ≤ v (z+3)-3*v (z+2)+3*v (z+1)-v z) :
    0 ≤ v (∑ i ∈ U, a i) - (∑ i ∈ U, v (a i)) -
      ∑ L ∈ T, (v (∑ i ∈ U.filter (inside L), a i) -
        ∑ i ∈ U.filter (inside L), v (a i)) := by
  let m := fun S : Finset ι => ∑ i ∈ S, a i
  let vc := fun S : Finset ι => ∑ i ∈ S, v (a i)
  let line := fun (S : Finset ι) (L : κ) => v (m (S.filter (inside L))) - vc (S.filter (inside L))
  let residual := fun S => v (m S) - vc S - ∑ L ∈ T, line S L
  change 0 ≤ residual U
  suffices h : ∀ S ⊆ U, 0 ≤ residual S from h U (by rfl)
  intro S hS
  induction S using Finset.induction_on with
  | empty =>
    simp [residual,line,m,vc,hv0]
  | insert x S hx ih =>
    have hsub : S ⊆ U := Finset.Subset.trans (Finset.subset_insert _ _) hS
    have hxU : x ∈ U := hS (Finset.mem_insert_self _ _)
    have hz : a x + m S ≤ B := by
      calc
        _ = m (insert x S) := (Finset.sum_insert hx).symm
        _ ≤ m U := Finset.sum_le_sum_of_subset hS
        _ ≤ B := hU
    have hm_y (y : ι) (hy : y ∈ S) :
        cover x y ∈ T ∧ ∀ L ∈ T, inside L x ∧ inside L y ↔ cover x y = L :=
      hcover x hxU y (hsub hy) (fun h => hx (h ▸ hy))
    let Tₓ := T.filter (fun L => inside L x)
    have hmaps (y : ι) (hy : y∈S) : cover x y ∈ Tₓ := by
      have h := hm_y y hy
      exact Finset.mem_filter.mpr ⟨h.1,((h.2 _ h.1).mpr rfl).1⟩
    have hpart : (∑ L ∈ Tₓ, m (S.filter (inside L))) = m S := by
      change (∑ L ∈ Tₓ, ∑ y ∈ S.filter (inside L), a y) = ∑ y ∈ S, a y
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro L hL
      obtain ⟨hLT,hLx⟩ := Finset.mem_filter.mp hL
      congr 1
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy,hLy⟩
        exact ⟨hy, ((hm_y y hy).2 L hLT).mp ⟨hLx,hLy⟩⟩
      · rintro ⟨hy,he⟩
        exact ⟨hy, (((hm_y y hy).2 L hLT).mpr he).2⟩
    let φ := fun t => v (a x+t)-v t-v (a x)
    have hφ0 : φ 0 = 0 := by simp [φ,hv0]
    have hφΔ := matroidDiscreteConvex_shiftDelta v B (a x) (by omega) hΔ
    have hcharge := matroidDiscreteConvex_sum Tₓ (fun L => m (S.filter (inside L)))
      φ (B-a x) hφ0 hφΔ (by rw [hpart]; omega)
    rw [hpart] at hcharge
    have hline (L : κ) :
        line (insert x S) L = line S L +
          if inside L x then φ (m (S.filter (inside L))) else 0 := by
      by_cases hxL : inside L x
      · have hnot : x ∉ S.filter (inside L) := fun h => hx (Finset.mem_filter.mp h).1
        dsimp only [line,m,vc,φ]
        rw [Finset.filter_insert,ite_eq_left hxL,ite_eq_left hxL,
          Finset.sum_insert hnot,Finset.sum_insert hnot]
        ring
      · dsimp only [line]
        simp only [Finset.filter_insert,hxL,ite_false,add_zero]
    have hsumLine :
        (∑ L ∈ T, line (insert x S) L) =
          (∑ L ∈ T, line S L) + ∑ L ∈ Tₓ, φ (m (S.filter (inside L))) := by
      rw [Finset.sum_congr rfl (fun L _ => hline L),Finset.sum_add_distrib]
      congr 1
      exact (Finset.sum_filter _ _).symm
    have hi := ih hsub
    unfold residual at hi ⊢
    rw [hsumLine, show m (insert x S) = a x+m S from Finset.sum_insert hx,
      show vc (insert x S) = v (a x)+vc S from Finset.sum_insert hx]
    dsimp only [φ] at hcharge
    linarith only [hi,hcharge]

/-- Two distinct actual points in a flat determine their actual line in it. -/
private theorem matroidRankTwoClosure_of_distinct_points {α : Type*} [Fintype α]
    (N : Matroid α) (P Q : Finset α)
    (hP : P ∈ matroidRankFlatFinsets N 1) (hQ : Q ∈ matroidRankFlatFinsets N 1)
    (hne : P ≠ Q) (L : Finset α) (hL : L ∈ matroidRankFlatFinsets N 2)
    (hPL : P ⊆ L) (hQL : Q ⊆ L) :
    matroidClosureFinset N (P ∪ Q) = L := by
  obtain ⟨hPf,hPr⟩ := (mem_matroidRankFlatFinsets N 1 P).mp hP
  obtain ⟨hQf,hQr⟩ := (mem_matroidRankFlatFinsets N 1 Q).mp hQ
  obtain ⟨hLf,hLr⟩ := (mem_matroidRankFlatFinsets N 2 L).mp hL
  have hsub := Finset.union_subset hPL hQL
  have htop := matroidFinsetRank_mono N (P ∪ Q) L hsub
  have hlo := matroidFinsetRank_mono N P (P ∪ Q) Finset.subset_union_left
  have hr : matroidFinsetRank N (P ∪ Q) = 2 := by
    by_contra h
    let G := matroidClosureFinset N (P ∪ Q)
    have hGr : matroidFinsetRank N G = 1 := by
      dsimp only [G]
      rw [matroidClosureFinset_rank]
      omega
    have hGf : N.IsFlat (G : Set α) := matroidClosureFinset_isFlat N _
    have hu : P ∪ Q ⊆ G := matroidSubset_closureFinset N _ (hsub.trans
      (matroidFlatFinset_subset_ground N L hLf))
    have heP := matroidClosureFinset_eq_flat_of_rank_eq N P G hGf
      (Finset.subset_union_left.trans hu) (hPr.trans hGr.symm)
    have heQ := matroidClosureFinset_eq_flat_of_rank_eq N Q G hGf
      (Finset.subset_union_right.trans hu) (hQr.trans hGr.symm)
    rw [matroidClosureFinset_eq_self N P hPf] at heP
    rw [matroidClosureFinset_eq_self N Q hQf] at heQ
    exact hne (heP.trans heQ.symm)
  exact matroidClosureFinset_eq_flat_of_rank_eq N _ L hLf hsub (hr.trans hLr.symm)

/-- Actual plane remainder from third differences on its mass grid. The
plane requires no assumption about the distribution or sizes of its lines. -/
theorem matroidRankThreeValue_nonneg_of_delta_three {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 3)
    (v : ℕ → ℚ) (hv0 : v 0 = 0)
    (hΔ : ∀ z, z+3 ≤ matroidNonloopMass N F →
      0 ≤ v (z+3)-3*v (z+2)+3*v (z+1)-v z) :
    0 ≤ matroidRankThreeValue N v F := by
  have hFf := ((mem_matroidRankFlatFinsets N 3 F).mp hF).1
  let U := matroidFlatsBelow N 1 F
  let T := matroidFlatsBelow N 2 F
  let a := matroidNonloopMass N
  let cover := fun P Q => matroidClosureFinset N (P ∪ Q)
  have hc (P : Finset α) (hP : P ∈ U) (Q : Finset α) (hQ : Q ∈ U) (hne : P ≠ Q) :
      cover P Q ∈ T ∧ ∀ L ∈ T, P ⊆ L ∧ Q ⊆ L ↔ cover P Q = L := by
    obtain ⟨hp,hPF⟩ := Finset.mem_filter.mp hP
    obtain ⟨hq,hQF⟩ := Finset.mem_filter.mp hQ
    obtain ⟨L,hL,_⟩ := matroidDistinctRankOneFlats_unique_line N P Q hp hq hne
    have he : cover P Q = L :=
      matroidRankTwoClosure_of_distinct_points N P Q hp hq hne L hL.1 hL.2.1 hL.2.2
    have hLF : L ⊆ F := by
      rw [← he]
      exact matroidClosureFinset_subset_flat N _ F hFf (Finset.union_subset hPF hQF)
    refine ⟨by rw [he]; exact Finset.mem_filter.mpr ⟨hL.1,hLF⟩,?_⟩
    intro L' hL'
    constructor
    · intro h
      exact matroidRankTwoClosure_of_distinct_points N P Q hp hq hne L'
        (Finset.mem_filter.mp hL').1 h.1 h.2
    · intro he'
      rw [← he',he]
      exact hL.2
  have hmF : a F = ∑ P ∈ U, a P := matroidNonloopMass_eq_sum_points N F hFf
  have hn := matroidPlaneRemainder_of_pair_cover U T a (fun L P => P ⊆ L) cover hc v
    (a F) hmF.symm.le hv0 hΔ
  unfold matroidRankThreeValue
  change 0 ≤ v (a F) - (∑ P ∈ U, v (a P)) - ∑ L ∈ T, matroidRankTwoValue N v L
  rw [hmF]
  have hs : (∑ L ∈ T, matroidRankTwoValue N v L) =
      ∑ L ∈ T, (v (∑ P ∈ U.filter (fun P => P ⊆ L), a P) -
        ∑ P ∈ U.filter (fun P => P ⊆ L), v (a P)) := by
    apply Finset.sum_congr rfl
    intro L hL
    obtain ⟨hL,hLF⟩ := Finset.mem_filter.mp hL
    have hLf := ((mem_matroidRankFlatFinsets N 2 L).mp hL).1
    have he : U.filter (fun P => P ⊆ L) = matroidFlatsBelow N 1 L := by
      ext P
      simp only [U,matroidFlatsBelow,Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2.trans hLF⟩,h.2⟩
    rw [he]
    unfold matroidRankTwoValue
    rw [matroidNonloopMass_eq_sum_points N L hLf]
    rfl
  rw [hs]
  exact hn

end
end DaisyRips
