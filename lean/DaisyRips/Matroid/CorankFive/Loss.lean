/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFive.Incidence
import DaisyRips.Matroid.CorankFour.Loss

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidRankFourValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) (F : Finset α) :
    matroidRankFourValue N (fun t => a*v t+b*w t) F =
      a*matroidRankFourValue N v F+b*matroidRankFourValue N w F := by
  simp only [matroidRankFourValue,matroidRankOneValue,matroidRankTwoValue_linear,
    matroidRankThreeValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankFourValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℚ) (a b : ℚ) :
    matroidThroughRankFourValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankFourValue N v+b*matroidThroughRankFourValue N w := by
  simp only [matroidThroughRankFourValue,matroidThroughRankThreeValue_linear,
    matroidRankFourValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

private theorem rankFive_point_chord_sum {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F:Set α))
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1,
      v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneValue N v P) =
      (matroidNonloopMass N F:ℚ)/A*B -
      ∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℚ)-matroidNonloopMass N P)*matroidRankOneValue N k P := by
  have hmass : (matroidNonloopMass N F:ℚ) =
      ∑ P ∈ matroidFlatsBelow N 1 F, (matroidNonloopMass N P:ℚ) := by
    exact_mod_cast matroidNonloopMass_eq_sum_points N F hF
  unfold matroidRankOneValue
  unfold matroidFlatsBelow at *
  rw [Finset.sum_congr rfl (fun P hP => hv P (Finset.mem_filter.mp hP).1),
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hmass]

/-- The local rank-four incidence cancellation on actual flats. -/
theorem matroidRankFourValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 4)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 4 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankFourValue N v F =
      (∑ P ∈ matroidFlatsBelow N 3 F,
        ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N P)*matroidRankThreeValue N k P) -
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankFourValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 4 F).mp hF).1
  have h1 := rankFive_point_chord_sum N F hf A B v k
    (fun P hP => hv P 1 (by decide) (by decide) hP)
  have h2 (L : Finset α) (hL : L ∈ matroidFlatsBelow N 2 F) :=
    matroidRankTwoValue_chord N L (Finset.mem_filter.mp hL).1 A B v k (by
      intro G hg
      exact hg.elim (hv G 1 (by decide) (by decide)) (hv G 2 (by decide) (by decide)))
  have h3 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 3 F) :=
    matroidRankThreeValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  unfold matroidRankFourValue
  rw [h1,hv F 4 (by decide) (by decide) hF,
    Finset.sum_congr rfl h2,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 1,
    Finset.sum_congr rfl h3,Finset.sum_sub_distrib,
    matroidRankCover_weighted_incidence N F hf 2]
  have split (r : ℕ) (q : Finset α → ℚ) :
      (∑ G ∈ matroidFlatsBelow N r F, ((A:ℚ)-matroidNonloopMass N G)*q G) =
      ((A:ℚ)-matroidNonloopMass N F)*(∑ G ∈ matroidFlatsBelow N r F,q G) +
        ∑ G ∈ matroidFlatsBelow N r F,
          ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N G)*q G := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    ring
  rw [split 1,split 2,split 3]
  simp only [matroidRankOneValue]
  ring

/-- The third incidence cancellation in the corank-five loss proof. -/
theorem matroidThroughRankFourValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 4 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidThroughRankFourValue N v = m/A*B + (m-A)*matroidThroughRankThreeValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 4,
        ((A:ℚ)-matroidNonloopMass N F)*matroidRankFourValue N k F := by
  dsimp only
  unfold matroidThroughRankFourValue
  rw [matroidThroughRankThreeValue_chord N A B v k
    (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG),
    Finset.sum_congr rfl (fun F hF => matroidRankFourValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib,matroidRankCover_global_incidence N 3]
  unfold matroidThroughRankThreeValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

def matroidCorankFiveTail {α : Type*} [Fintype α] (M : Matroid α) : ℚ :=
  (2:ℚ)^M✶.loops.toFinset.card *
    ((M.E.toFinset.card-M✶.loops.toFinset.card-matroidCorankFiveCap M-1).choose 3:ℚ)

def matroidCorankFivePotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℚ :=
  matroidFlatContribution M.E.toFinset.card (M✶.loops.toFinset.card+t) -
    matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card -
    matroidCorankFiveTail M * matroidNonemptyChoice t

/-- The circuit coefficient for each actual hyperplane dominates the
common coefficient at the largest hyperplane mass. -/
theorem matroidSphereLoss_dual_rank_five_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=5) :
    matroidBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidThroughRankFourValue M✶ (matroidCorankFivePotential M) +
      matroidCorankFiveTail M * matroidThroughRankThreeValue M✶ matroidNonemptyChoice := by
  let n := M.E.toFinset.card
  let l := M✶.loops.toFinset.card
  let v := fun t => matroidFlatContribution n (l+t)-matroidFlatContribution n l
  let c := matroidCorankFiveTail M
  have hlin :
      matroidThroughRankFourValue M✶ v = matroidThroughRankFourValue M✶ (matroidCorankFivePotential M)
        + c*matroidThroughRankFourValue M✶ matroidNonemptyChoice := by
    have h := matroidThroughRankFourValue_linear M✶ (matroidCorankFivePotential M) matroidNonemptyChoice 1 c
    have he : (fun t => 1*matroidCorankFivePotential M t+c*matroidNonemptyChoice t) = v := by
      funext t
      unfold matroidCorankFivePotential
      dsimp only [c,v,l,n]
      ring
    rw [he] at h
    simpa only [one_mul] using h
  have hdom :
      c*(∑ F ∈ matroidRankFlatFinsets M✶ 4, matroidHyperplaneSigma M✶ F) ≤
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 4,
        ((n-F.card-1).choose 3:ℚ)* matroidHyperplaneSigma M✶ F) := by
    dsimp only [c,matroidCorankFiveTail,l,n]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    apply mul_le_mul_of_nonneg_right _ (matroidHyperplaneSigma_nonneg M✶ F hF)
    apply Nat.cast_le.mpr
    apply Nat.choose_le_choose
    have hcap := Finset.le_sup (f:=matroidNonloopMass M✶) hF
    change matroidNonloopMass M✶ F ≤ matroidCorankFiveCap M at hcap
    rw [matroidFlat_card_eq_loopMass M✶ F ((mem_matroidRankFlatFinsets M✶ 4 F).mp hF).1]
    omega
  have hw : matroidThroughRankFourValue M✶ matroidNonemptyChoice =
      matroidThroughRankThreeValue M✶ matroidNonemptyChoice +
      ∑ F ∈ matroidRankFlatFinsets M✶ 4, matroidHyperplaneSigma M✶ F := rfl
  rw [hw] at hlin
  have hb := matroidSphereCount_dual_rank_five_incidence M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
    matroidBooleanBeta n - matroidFlatContribution n l - matroidThroughRankFourValue M✶ v +
      (2:ℚ)^l*(∑ F ∈ matroidRankFlatFinsets M✶ 4,
        ((n-F.card-1).choose 3:ℚ)*matroidHyperplaneSigma M✶ F) at hb
  rw [hlin,mul_add] at hb
  change matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution n l + matroidThroughRankFourValue M✶ (matroidCorankFivePotential M) +
        c*matroidThroughRankThreeValue M✶ matroidNonemptyChoice
  linarith only [hb,hdom]


/-- Three successive incidence cancellations reduce the actual rank-five
loss to class values. The unproved sign inputs remain explicit. -/
theorem matroidSphereLoss_dual_rank_five_chord_upper {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=5) (K H K₀ : ℚ)
    (hfour : let A:=matroidCorankFiveCap M
      let v:=matroidCorankFivePotential M
      let k:=matroidMassChord A (v A) v
      ∀ F ∈ matroidRankFlatFinsets M✶ 4, matroidNonloopMass M✶ F<A →
        0≤matroidRankFourValue M✶ k F)
    (hthree : let A:=matroidCorankFiveCap M
      let v:=matroidCorankFivePotential M
      let k:=matroidMassChord A (v A) v
      let h:=matroidMassChord A K k
      let k₀:=matroidMassChord A (matroidNonemptyChoice A) matroidNonemptyChoice
      ∀ F ∈ matroidRankFlatFinsets M✶ 3,
        0≤matroidRankThreeValue M✶ h F ∧ 0≤matroidRankThreeValue M✶ k₀ F)
    (htwo : let A:=matroidCorankFiveCap M
      let v:=matroidCorankFivePotential M
      let k:=matroidMassChord A (v A) v
      let h:=matroidMassChord A K k
      let j:=matroidMassChord A H h
      let k₀:=matroidMassChord A (matroidNonemptyChoice A) matroidNonemptyChoice
      let h₀:=matroidMassChord A K₀ k₀
      ∀ L ∈ matroidRankFlatFinsets M✶ 2,
        0≤matroidRankTwoValue M✶ j L ∧ 0≤matroidRankTwoValue M✶ h₀ L) :
    let N := M✶
    let A := matroidCorankFiveCap M
    let m := (matroidNonloopMass N N.E.toFinset : ℚ)
    let g := m-A
    let v := matroidCorankFivePotential M
    let k := matroidMassChord A (v A) v
    let h := matroidMassChord A K k
    let j := matroidMassChord A H h
    let k₀ := matroidMassChord A (matroidNonemptyChoice A) matroidNonemptyChoice
    let h₀ := matroidMassChord A K₀ k₀
    matroidBooleanBeta M.E.toFinset.card - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) ≤
      matroidFlatContribution M.E.toFinset.card N.loops.toFinset.card +
      m/A*(v A+g*K+g^2*H) + g^3*(∑ P ∈ matroidRankFlatFinsets N 1,matroidRankOneValue N j P) +
      matroidCorankFiveTail M*(m/A*(matroidNonemptyChoice A+g*K₀) +
        g^2*(∑ P ∈ matroidRankFlatFinsets N 1,matroidRankOneValue N h₀ P)) := by
  dsimp only at hfour hthree htwo ⊢
  let N := M✶
  let A := matroidCorankFiveCap M
  let m := (matroidNonloopMass N N.E.toFinset:ℚ)
  let g := m-A
  let v := matroidCorankFivePotential M
  let k := matroidMassChord A (v A) v
  let h := matroidMassChord A K k
  let j := matroidMassChord A H h
  let w := matroidNonemptyChoice
  let k₀ := matroidMassChord A (w A) w
  let h₀ := matroidMassChord A K₀ k₀
  have hA : 0<A := by
    have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr
      (by change 0<M✶.eRank.toNat; simp [hr])
    rw [matroidHyperplaneFinsets_rank_five N hr] at hne
    obtain ⟨F,hF⟩ := hne
    have hge := matroidFinsetRank_le_nonloopMass N F
    rw [((mem_matroidRankFlatFinsets N 4 F).mp hF).2] at hge
    exact (by decide : 0<4).trans_le (hge.trans (Finset.le_sup (f:=matroidNonloopMass N) hF))
  have hm_nat : A ≤ matroidNonloopMass N N.E.toFinset := by
    apply Finset.sup_le
    intro F hF
    exact matroidNonloopMass_mono N (matroidFlatFinset_subset_ground N F
      ((mem_matroidRankFlatFinsets N 4 F).mp hF).1)
  have hm : 0≤g := sub_nonneg.mpr (by
    change (A:ℚ) ≤ (matroidNonloopMass N N.E.toFinset:ℚ)
    exact_mod_cast hm_nat)
  have hProper (r : ℕ) (hl : r≤3) (L : Finset α) (hL : L∈matroidRankFlatFinsets N r) :
      matroidNonloopMass N L<A := by
    have hB := matroidRankFive_flat_mass_add_rank_gap_le_cap N hr r (by omega) L hL
    change matroidNonloopMass N L + (4-r) ≤ A at hB
    omega
  have repr (B : ℚ) (f : ℕ→ℚ) (G : Finset α) (r : ℕ) (hr₃ : r≤3)
      (hG : G∈matroidRankFlatFinsets N r) :
      f (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℚ)/A*B -
        ((A:ℚ)-matroidNonloopMass N G)*matroidMassChord A B f (matroidNonloopMass N G) :=
    matroidMassChord_repr A B f _ (Or.inl (hProper r hr₃ G hG).ne) hA
  have t₄ := matroidThroughRankFourValue_chord N A (v A) v k (by
    intro G r _ _ _
    apply matroidMassChord_repr _ _ _ _ (Or.inr rfl) hA)
  have t₃ := matroidThroughRankThreeValue_chord N A K k h
    (fun G r _ hr₃ hG => repr K k G r hr₃ hG)
  have t₃w := matroidThroughRankThreeValue_chord N A (w A) w k₀
    (fun G r _ hr₃ hG => repr (w A) w G r hr₃ hG)
  have t₂ := matroidThroughRankTwoValue_chord N A H h j (by
    intro G hG
    exact hG.elim (repr H h G 1 (by decide)) (repr H h G 2 (by decide)))
  have t₂w := matroidThroughRankTwoValue_chord N A K₀ k₀ h₀ (by
    intro G hG
    exact hG.elim (repr K₀ k₀ G 1 (by decide)) (repr K₀ k₀ G 2 (by decide)))
  dsimp only at t₄ t₃ t₃w t₂ t₂w
  have pos4 : 0 ≤ ∑ F ∈ matroidRankFlatFinsets N 4,
      ((A:ℚ)-matroidNonloopMass N F)*matroidRankFourValue N k F := by
    apply Finset.sum_nonneg
    intro F hF
    have hcap : matroidNonloopMass N F≤A := Finset.le_sup hF
    rcases hcap.lt_or_eq with hh | hh
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hh.le)) (hfour F hF hh)
    · rw [hh]
      simp
  have pos3 (f : ℕ→ℚ)
      (hf : ∀ F∈matroidRankFlatFinsets N 3,0≤matroidRankThreeValue N f F) :
      0 ≤ ∑ F ∈ matroidRankFlatFinsets N 3,
        ((A:ℚ)-matroidNonloopMass N F)*matroidRankThreeValue N f F := by
    apply Finset.sum_nonneg
    intro F hF
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hProper 3 le_rfl F hF).le)) (hf F hF)
  have pos2 (f : ℕ→ℚ)
      (hf : ∀ L∈matroidRankFlatFinsets N 2,0≤matroidRankTwoValue N f L) :
      0 ≤ ∑ L ∈ matroidRankFlatFinsets N 2,
        ((A:ℚ)-matroidNonloopMass N L)*matroidRankTwoValue N f L := by
    apply Finset.sum_nonneg
    intro L hL
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hProper 2 (by decide) L hL).le)) (hf L hL)
  have b₂ : matroidThroughRankTwoValue N h ≤ m/A*H+g*∑ P∈matroidRankFlatFinsets N 1,
      matroidRankOneValue N j P := by
    have hp := pos2 j (fun L hL => (htwo L hL).1)
    change matroidThroughRankTwoValue N h = m/A*H+g*(_)-_ at t₂
    linarith only [t₂,hp]
  have b₂w : matroidThroughRankTwoValue N k₀ ≤ m/A*K₀+g*∑ P∈matroidRankFlatFinsets N 1,
      matroidRankOneValue N h₀ P := by
    have hp := pos2 h₀ (fun L hL => (htwo L hL).2)
    change matroidThroughRankTwoValue N k₀ = m/A*K₀+g*(_)-_ at t₂w
    linarith only [t₂w,hp]
  have b₃ : matroidThroughRankThreeValue N k ≤
      m/A*K+g*(m/A*H+g*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneValue N j P) := by
    have hp := pos3 h (fun F hF => (hthree F hF).1)
    change matroidThroughRankThreeValue N k = m/A*K+g*matroidThroughRankTwoValue N h-_ at t₃
    rw [t₃]
    exact (sub_le_self _ hp).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b₂ hm))
  have b₃w : matroidThroughRankThreeValue N w ≤
      m/A*(w A+g*K₀)+g^2*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneValue N h₀ P := by
    have hp := pos3 k₀ (fun F hF => (hthree F hF).2)
    change matroidThroughRankThreeValue N w = m/A*w A+g*matroidThroughRankTwoValue N k₀-_ at t₃w
    rw [t₃w]
    exact ((sub_le_self _ hp).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left b₂w hm))).trans_eq (by ring)
  have b₄ : matroidThroughRankFourValue N v ≤
      m/A*(v A+g*K+g^2*H)+g^3*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneValue N j P := by
    change matroidThroughRankFourValue N v = m/A*v A+g*matroidThroughRankThreeValue N k-_ at t₄
    rw [t₄]
    exact ((sub_le_self _ pos4).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left b₃ hm))).trans_eq (by ring)
  have hc : 0≤matroidCorankFiveTail M := by unfold matroidCorankFiveTail; positivity
  exact (matroidSphereLoss_dual_rank_five_split M hr).trans
    (add_le_add (add_le_add le_rfl b₄) (mul_le_mul_of_nonneg_left b₃w hc) |>.trans_eq (by
      change matroidFlatContribution M.E.toFinset.card N.loops.toFinset.card +
          (m/A*(v A+g*K+g^2*H)+g^3*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneValue N j P) +
          matroidCorankFiveTail M*(m/A*(w A+g*K₀)+g^2*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneValue N h₀ P) = _
      ring))

end
end DaisyRips
