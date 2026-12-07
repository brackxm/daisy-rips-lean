/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFour.Incidence

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidRankTwoValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) (L : Finset α) :
    matroidRankTwoValue N (fun t => a*v t+b*w t) L =
      a*matroidRankTwoValue N v L+b*matroidRankTwoValue N w L := by
  simp only [matroidRankTwoValue,matroidRankOneValue,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidRankThreeValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) (F : Finset α) :
    matroidRankThreeValue N (fun t => a*v t+b*w t) F =
      a*matroidRankThreeValue N v F+b*matroidRankThreeValue N w F := by
  simp only [matroidRankThreeValue,matroidRankOneValue,matroidRankTwoValue_linear,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankThreeValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) :
    matroidThroughRankThreeValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankThreeValue N v+b*matroidThroughRankThreeValue N w := by
  simp only [matroidThroughRankThreeValue,matroidThroughRankTwoValue,matroidRankOneValue,
    matroidRankTwoValue_linear,matroidRankThreeValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

def matroidCorankFourCap {α : Type*} [Fintype α] (M : Matroid α) : ℕ :=
  (matroidRankFlatFinsets M✶ 3).sup (matroidNonloopMass M✶)

def matroidCorankFourTail {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  (2:ℚ)^M✶.loops.toFinset.card *
    ((M.E.toFinset.card-M✶.loops.toFinset.card-matroidCorankFourCap M-1).choose 3:ℚ)

def matroidCorankFourPotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℚ :=
  matroidFlatContribution M.E.toFinset.card (M✶.loops.toFinset.card+t) -
    matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
    matroidCorankFourTail M * matroidNonemptyChoice t

/-- The rank-four loss split, with all actual circuit corrections
bounded by their common cap coefficient. -/
theorem matroidSphereLoss_dual_rank_four_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=4) :
    matroidBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidThroughRankThreeValue M✶ (matroidCorankFourPotential M) +
      matroidCorankFourTail M * matroidThroughRankTwoValue M✶ matroidNonemptyChoice := by
  let n := M.E.toFinset.card
  let l := M✶.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  let c := matroidCorankFourTail M
  have hlin :
      matroidThroughRankThreeValue M✶ v = matroidThroughRankThreeValue M✶ (matroidCorankFourPotential M)
        + c*matroidThroughRankThreeValue M✶ matroidNonemptyChoice := by
    have h := matroidThroughRankThreeValue_linear M✶ (matroidCorankFourPotential M) matroidNonemptyChoice 1 c
    have he : (fun t => 1*matroidCorankFourPotential M t+c*matroidNonemptyChoice t) = v := by
      funext t
      unfold matroidCorankFourPotential
      dsimp only [c,v,l,n]
      ring
    rw [he] at h
    simpa only [one_mul] using h
  have hdom :
      c*(∑ F ∈ matroidRankFlatFinsets M✶ 3, matroidPlaneSigma M✶ F) ≤
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 3,
        ((n-F.card-1).choose 3:ℚ)* matroidPlaneSigma M✶ F) := by
    dsimp only [c,matroidCorankFourTail,l,n]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    apply mul_le_mul_of_nonneg_right _ (matroidPlaneSigma_nonneg M✶ F hF)
    apply Nat.cast_le.mpr
    apply Nat.choose_le_choose
    have hcap := Finset.le_sup (f:=matroidNonloopMass M✶) hF
    change matroidNonloopMass M✶ F ≤ matroidCorankFourCap M at hcap
    rw [matroidFlat_card_eq_loopMass M✶ F ((mem_matroidRankFlatFinsets M✶ 3 F).mp hF).1]
    omega
  -- Regroup only the w term, not the already-adjusted potential.
  have hw : matroidThroughRankThreeValue M✶ matroidNonemptyChoice =
      matroidThroughRankTwoValue M✶ matroidNonemptyChoice +
      ∑ F ∈ matroidRankFlatFinsets M✶ 3, matroidPlaneSigma M✶ F := rfl
  rw [hw] at hlin
  have hb := matroidSphereCount_dual_rank_four_incidence M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankThreeValue M✶ v +
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 3,
        ((n-F.card-1).choose 3:ℚ)*matroidPlaneSigma M✶ F) at hb
  rw [hlin,mul_add] at hb
  change matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution n l + matroidThroughRankThreeValue M✶ (matroidCorankFourPotential M) +
        c*matroidThroughRankTwoValue M✶ matroidNonemptyChoice
  linarith only [hb,hdom]

/-- The plane-to-line and line-to-point upper bound. The
three local remainder signs are displayed explicitly as hypotheses. -/
theorem matroidSphereLoss_dual_rank_four_chord_upper {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=4) (B : ℚ)
    (hplane : let A:=matroidCorankFourCap M
      let v:=matroidCorankFourPotential M
      let k:=matroidMassChord A (v A) v
      ∀ F ∈ matroidRankFlatFinsets M✶ 3, matroidNonloopMass M✶ F<A → 0≤matroidRankThreeValue M✶ k F)
    (hline : let A:=matroidCorankFourCap M
      let v:=matroidCorankFourPotential M
      let k:=matroidMassChord A (v A) v
      let h:=matroidMassChord A B k
      let k₀:=matroidMassChord A (matroidNonemptyChoice A) matroidNonemptyChoice
      ∀ L ∈ matroidRankFlatFinsets M✶ 2, 0≤matroidRankTwoValue M✶ h L ∧
        0≤matroidRankTwoValue M✶ k₀ L) :
    let N := M✶
    let A := matroidCorankFourCap M
    let m := (matroidNonloopMass N N.E.toFinset : ℚ)
    let g := m-A
    let v := matroidCorankFourPotential M
    let k := matroidMassChord A (v A) v
    let h := matroidMassChord A B k
    let k₀ := matroidMassChord A (matroidNonemptyChoice A) matroidNonemptyChoice
    matroidBooleanBeta M.E.toFinset.card - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card N.loops.toFinset.card + m/A*v A +
      g*m/A*B + g^2*(∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N h P) +
      matroidCorankFourTail M*(m/A*matroidNonemptyChoice A +
        g*(∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N k₀ P)) := by
  dsimp only at hplane hline ⊢
  let N := M✶
  let A := matroidCorankFourCap M
  let m := (matroidNonloopMass N N.E.toFinset:ℚ)
  let g := m-A
  let v := matroidCorankFourPotential M
  let k := matroidMassChord A (v A) v
  let h := matroidMassChord A B k
  let w := matroidNonemptyChoice
  let k₀ := matroidMassChord A (w A) w
  have hA : 0<A := by
    have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr
      (by change 0<M✶.eRank.toNat; simp [hr])
    rw [matroidHyperplaneFinsets_rank_four N hr] at hne
    obtain ⟨F,hF⟩ := hne
    have hge := matroidFinsetRank_le_nonloopMass N F
    rw [((mem_matroidRankFlatFinsets N 3 F).mp hF).2] at hge
    exact (by decide : 0<3).trans_le (hge.trans (Finset.le_sup (f:=matroidNonloopMass N) hF))
  have hm_nat : A ≤ matroidNonloopMass N N.E.toFinset := by
    apply Finset.sup_le
    intro F hF
    exact matroidNonloopMass_mono N (matroidFlatFinset_subset_ground N F
      ((mem_matroidRankFlatFinsets N 3 F).mp hF).1)
  have hm : 0≤g := sub_nonneg.mpr (by
    change (A:ℚ) ≤ (matroidNonloopMass N N.E.toFinset:ℚ)
    exact_mod_cast hm_nat)
  have hProper (r : ℕ) (hl : r≤2) (L : Finset α) (hL : L∈matroidRankFlatFinsets N r) :
      matroidNonloopMass N L<A := by
    have h := matroidRankFour_flat_mass_add_rank_gap_le_cap N hr r (by omega) L hL
    change matroidNonloopMass N L + (3-r) ≤ A at h
    omega
  have h₃ := matroidThroughRankThreeValue_chord N A (v A) v k (by
    intro _ _ _ _ _
    apply matroidMassChord_repr _ _ _ _ (Or.inr rfl) hA)
  have h₂ := matroidThroughRankTwoValue_chord N A B k h (by
    intro L hL
    have hl : matroidNonloopMass N L < A := by
      rcases hL with hp | hl
      · exact hProper 1 (by decide) L hp
      · exact hProper 2 le_rfl L hl
    apply matroidMassChord_repr _ _ _ _ (Or.inl hl.ne) hA)
  have h₂w := matroidThroughRankTwoValue_chord N A (w A) w k₀ (by
    intro _ _
    apply matroidMassChord_repr _ _ _ _ (Or.inr rfl) hA)
  dsimp only at h₃ h₂ h₂w
  have hp : 0 ≤ ∑ F ∈ matroidRankFlatFinsets N 3,
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankThreeValue N k F := by
    apply Finset.sum_nonneg
    intro F hF
    have hcap : matroidNonloopMass N F≤A := Finset.le_sup hF
    rcases hcap.lt_or_eq with hh | hh
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hh.le)) (hplane F hF hh)
    · rw [hh]
      simp
  have hl : 0 ≤ ∑ L ∈ matroidRankFlatFinsets N 2,
      ((A:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N h L := by
    apply Finset.sum_nonneg
    intro L hL
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hProper 2 le_rfl L hL).le)) (hline L hL).1
  have hwl : 0 ≤ ∑ L ∈ matroidRankFlatFinsets N 2,
      ((A:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N k₀ L := by
    apply Finset.sum_nonneg
    intro L hL
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hProper 2 le_rfl L hL).le)) (hline L hL).2
  have hLe : matroidThroughRankTwoValue N k ≤ m/A*B+g*∑ P ∈ matroidRankFlatFinsets N 1,
      matroidRankOneValue N h P := by
    change matroidThroughRankTwoValue N k = m/A*B +
      g*(∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N h P) - _ at h₂
    linarith only [h₂,hl]
  have hLw : matroidThroughRankTwoValue N w ≤ m/A*w A+g*∑ P ∈ matroidRankFlatFinsets N 1,
      matroidRankOneValue N k₀ P := by
    change matroidThroughRankTwoValue N w = m/A*w A +
      g*(∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N k₀ P) - _ at h₂w
    linarith only [h₂w,hwl]
  have hV : matroidThroughRankThreeValue N v ≤ m/A*v A+g*m/A*B+g^2*∑ P ∈ matroidRankFlatFinsets N 1,
      matroidRankOneValue N h P := by
    change matroidThroughRankThreeValue N v = m/A*v A + g*matroidThroughRankTwoValue N k - _ at h₃
    rw [h₃]
    calc
      _ ≤ m/A*v A+g*matroidThroughRankTwoValue N k := sub_le_self _ hp
      _ ≤ m/A*v A+g*(m/A*B+g*∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N h P) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hLe hm)
      _ = _ := by ring
  have hc : 0≤matroidCorankFourTail M := by unfold matroidCorankFourTail; positivity
  exact (matroidSphereLoss_dual_rank_four_split M hr).trans
    (add_le_add (add_le_add le_rfl hV) (mul_le_mul_of_nonneg_left hLw hc) |>.trans_eq (by
      change matroidFlatContribution M.E.toFinset.card N.loops.toFinset.card +
          (m/A*v A+g*m/A*B+g^2*∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N h P) +
          matroidCorankFourTail M*(m/A*w A+g*∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N k₀ P) =
        matroidFlatContribution M.E.toFinset.card N.loops.toFinset.card + m/A*v A+
          g*m/A*B+g^2*(∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N h P)+
          matroidCorankFourTail M*(m/A*w A+g*∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneValue N k₀ P)
      ring))

end
end DaisyRips
