/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! Scalar projection from a simplex onto the cone on its graph one-skeleton.
Only finite maxima and real inequalities occur here. -/

namespace DaisyRips

section StarConeScalar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Threshold forbidding a nonedge or a third positive leaf. -/
noncomputable def starConeThreshold (K : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ := by
  classical
  exact max 0 (max
    ((Finset.univ : Finset V).sup' ⟨v, Finset.mem_univ v⟩
      (fun w => if w ≠ v ∧ ¬ K.Adj v w then x w else 0))
    ((Finset.univ : Finset (V × V)).sup' ⟨(v, v), Finset.mem_univ (v, v)⟩
      (fun wz => if wz.1 ≠ v ∧ wz.2 ≠ v ∧ wz.1 ≠ wz.2
        then min (x wz.1) (x wz.2) else 0)))

noncomputable def starConeLeaf (K : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  max 0 (x v - starConeThreshold K x v)

noncomputable def starConeLeafSupport (K : SimpleGraph V) (x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 0 < starConeLeaf K x v)

theorem starConeThreshold_nonneg (K : SimpleGraph V) (x : V → ℝ) (v : V) :
    0 ≤ starConeThreshold K x v := by
  classical
  unfold starConeThreshold
  exact le_max_left _ _

theorem starConeThreshold_nonadj (K : SimpleGraph V) (x : V → ℝ)
    {v w : V} (hw : w ≠ v) (hn : ¬ K.Adj v w) :
    x w ≤ starConeThreshold K x v := by
  classical
  have hcond : w ≠ v ∧ ¬ K.Adj v w := ⟨hw, hn⟩
  have h : x w ≤ (Finset.univ : Finset V).sup' ⟨v, Finset.mem_univ v⟩
      (fun w => if w ≠ v ∧ ¬ K.Adj v w then x w else 0) := by
    simpa only [ite_eq_left hcond] using
      (Finset.le_sup' (fun w => if w ≠ v ∧ ¬ K.Adj v w then x w else 0)
        (Finset.mem_univ w))
  unfold starConeThreshold
  exact h.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem starConeThreshold_pair (K : SimpleGraph V) (x : V → ℝ)
    {v w z : V} (hw : w ≠ v) (hz : z ≠ v) (hwz : w ≠ z) :
    min (x w) (x z) ≤ starConeThreshold K x v := by
  classical
  have hcond : w ≠ v ∧ z ≠ v ∧ w ≠ z := ⟨hw, hz, hwz⟩
  have h : min (x w) (x z) ≤ (Finset.univ : Finset (V × V)).sup'
      ⟨(v, v), Finset.mem_univ (v, v)⟩
      (fun wz => if wz.1 ≠ v ∧ wz.2 ≠ v ∧ wz.1 ≠ wz.2
        then min (x wz.1) (x wz.2) else 0) := by
    simpa only [ite_eq_left hcond] using
      (Finset.le_sup'
        (fun wz : V × V => if wz.1 ≠ v ∧ wz.2 ≠ v ∧ wz.1 ≠ wz.2
          then min (x wz.1) (x wz.2) else 0) (Finset.mem_univ (w, z)))
  unfold starConeThreshold
  exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem starConeThreshold_le (K : SimpleGraph V) (x : V → ℝ) (v : V) {a : ℝ}
    (ha : 0 ≤ a)
    (hn : ∀ w, w ≠ v → ¬ K.Adj v w → x w ≤ a)
    (hp : ∀ w z, w ≠ v → z ≠ v → w ≠ z → min (x w) (x z) ≤ a) :
    starConeThreshold K x v ≤ a := by
  classical
  unfold starConeThreshold
  refine max_le ha (max_le ?_ ?_)
  · apply Finset.sup'_le
    intro w _
    split_ifs with h
    · exact hn w h.1 h.2
    · exact ha
  · apply Finset.sup'_le
    intro wz _
    split_ifs with h
    · exact hp wz.1 wz.2 h.1 h.2.1 h.2.2
    · exact ha

theorem starConeLeaf_nonneg (K : SimpleGraph V) (x : V → ℝ) (v : V) :
    0 ≤ starConeLeaf K x v := le_max_left _ _

theorem starConeLeaf_le (K : SimpleGraph V) (x : V → ℝ) (v : V)
    (hx : 0 ≤ x v) : starConeLeaf K x v ≤ x v := by
  unfold starConeLeaf
  exact max_le hx (sub_le_self _ (starConeThreshold_nonneg K x v))

theorem starConeLeaf_pos_iff (K : SimpleGraph V) (x : V → ℝ) (v : V) :
    0 < starConeLeaf K x v ↔ starConeThreshold K x v < x v := by
  unfold starConeLeaf
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact (lt_irrefl _ h).elim
    · linarith
  · intro h
    right
    linarith

theorem starConeLeaf_eq_zero (K : SimpleGraph V) (x : V → ℝ) (v : V)
    (hx : x v ≤ starConeThreshold K x v) : starConeLeaf K x v = 0 := by
  exact max_eq_left (sub_nonpos.mpr hx)

@[simp] theorem mem_starConeLeafSupport (K : SimpleGraph V) (x : V → ℝ) (v : V) :
    v ∈ starConeLeafSupport K x ↔ 0 < starConeLeaf K x v := by
  classical
  simp [starConeLeafSupport]

theorem starConeLeafSupport_clique (K : SimpleGraph V) (x : V → ℝ)
    {v w : V} (hv : v ∈ starConeLeafSupport K x)
    (hw : w ∈ starConeLeafSupport K x) (hvw : v ≠ w) : K.Adj v w := by
  have hv' := (starConeLeaf_pos_iff K x v).mp ((mem_starConeLeafSupport K x v).mp hv)
  have hw' := (starConeLeaf_pos_iff K x w).mp ((mem_starConeLeafSupport K x w).mp hw)
  by_contra hn
  have hn' : ¬ K.Adj w v := fun h => hn (K.adj_symm h)
  have h₁ := starConeThreshold_nonadj K x hvw.symm hn
  have h₂ := starConeThreshold_nonadj K x hvw hn'
  linarith

private theorem starCone_no_smallest (K : SimpleGraph V) (x : V → ℝ)
    {v w z : V} (hv : 0 < starConeLeaf K x v)
    (hw : w ≠ v) (hz : z ≠ v) (hwz : w ≠ z)
    (hvw : x v ≤ x w) (hvz : x v ≤ x z) : False := by
  have h₁ := starConeThreshold_pair K x hw hz hwz
  have h₂ := (starConeLeaf_pos_iff K x v).mp hv
  have h₃ := le_min hvw hvz
  linarith

theorem starConeLeaf_no_three (K : SimpleGraph V) (x : V → ℝ)
    {a b c : V} (ha : 0 < starConeLeaf K x a)
    (hb : 0 < starConeLeaf K x b) (hc : 0 < starConeLeaf K x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  by_cases h₁ : x a ≤ x b
  · by_cases h₂ : x a ≤ x c
    · exact starCone_no_smallest K x ha hab.symm hac.symm hbc h₁ h₂
    · exact starCone_no_smallest K x hc hac hbc hab
        (le_of_lt (lt_of_not_ge h₂)) (by linarith)
  · by_cases h₂ : x b ≤ x c
    · exact starCone_no_smallest K x hb hab hbc.symm hac
        (le_of_lt (lt_of_not_ge h₁)) h₂
    · exact starCone_no_smallest K x hc hac hbc hab
        (by linarith) (le_of_lt (lt_of_not_ge h₂))

theorem starConeLeafSupport_card_le_two (K : SimpleGraph V) (x : V → ℝ) :
    (starConeLeafSupport K x).card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (lt_of_not_ge h)
  exact starConeLeaf_no_three K x
    ((mem_starConeLeafSupport K x a).mp ha)
    ((mem_starConeLeafSupport K x b).mp hb)
    ((mem_starConeLeafSupport K x c).mp hc) hab hac hbc

omit [Fintype V] in
/-- In a set of at most two points, a vertex and two distinct others cannot all occur. -/
theorem starCone_pair_outside {σ : Finset V} (hσ : σ.card ≤ 2)
    {v w z : V} (hv : v ∈ σ) (hw : w ≠ v) (hz : z ≠ v) (hwz : w ≠ z) :
    w ∉ σ ∨ z ∉ σ := by
  by_contra h
  push Not at h
  have hc : 2 < σ.card := Finset.two_lt_card_iff.mpr
    ⟨v, w, z, hv, h.1, h.2, hw.symm, hz.symm, hwz⟩
  omega

/-- The projection fixes every point supported on a vertex or edge. -/
theorem starConeLeaf_eq_self (K : SimpleGraph V) (x : V → ℝ)
    (σ : Finset V) (hσ : σ.card ≤ 2)
    (hcl : ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → K.Adj v w)
    (hx : ∀ v, 0 ≤ x v) (hs : ∀ v, v ∉ σ → x v = 0) (v : V) :
    starConeLeaf K x v = x v := by
  by_cases hv : v ∈ σ
  · have ht : starConeThreshold K x v ≤ 0 := by
      apply starConeThreshold_le K x v le_rfl
      · intro w hw hn
        have hws : w ∉ σ := fun h => hn (hcl v hv w h hw.symm)
        exact le_of_eq (hs w hws)
      · intro w z hw hz hwz
        rcases starCone_pair_outside hσ hv hw hz hwz with h | h
        · exact (min_le_left _ _).trans (le_of_eq (hs w h))
        · exact (min_le_right _ _).trans (le_of_eq (hs z h))
    have ht0 := le_antisymm ht (starConeThreshold_nonneg K x v)
    unfold starConeLeaf
    rw [ht0, sub_zero, max_eq_right (hx v)]
  · have hx0 := hs v hv
    rw [hx0]
    apply starConeLeaf_eq_zero
    rw [hx0]
    exact starConeThreshold_nonneg K x v

/-- Three vertices supply two distinct vertices other than any prescribed one. -/
theorem starCone_two_others (hV : 3 ≤ Fintype.card V) (v : V) :
    ∃ w z : V, w ≠ v ∧ z ≠ v ∧ w ≠ z := by
  classical
  have hc : 1 < ((Finset.univ : Finset V).erase v).card := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset V).erase v).card)
  obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_ne hc w
  exact ⟨w, z, (Finset.mem_erase.mp hw).1,
    (Finset.mem_erase.mp hz).1, hzw.symm⟩

/-- Adding a uniform nonnegative background to an edge-supported vector and
projecting recovers the vector exactly, provided there are at least three vertices. -/
theorem starConeLeaf_shift_eq (K : SimpleGraph V) (b : V → ℝ)
    (σ : Finset V) (hσ : σ.card ≤ 2)
    (hcl : ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → K.Adj v w)
    (hb : ∀ v, 0 ≤ b v) (hs : ∀ v, v ∉ σ → b v = 0)
    {α : ℝ} (hα : 0 ≤ α) (hV : 3 ≤ Fintype.card V) (v : V) :
    starConeLeaf K (fun w => α + b w) v = b v := by
  have htlow : α ≤ starConeThreshold K (fun w => α + b w) v := by
    obtain ⟨w, z, hw, hz, hwz⟩ := starCone_two_others hV v
    exact (le_min (by linarith [hb w]) (by linarith [hb z])).trans
      (starConeThreshold_pair K (fun w => α + b w) hw hz hwz)
  by_cases hv : v ∈ σ
  · have htup : starConeThreshold K (fun w => α + b w) v ≤ α := by
      apply starConeThreshold_le K (fun w => α + b w) v hα
      · intro w hw hn
        have hws : w ∉ σ := fun h => hn (hcl v hv w h hw.symm)
        simp [hs w hws]
      · intro w z hw hz hwz
        rcases starCone_pair_outside hσ hv hw hz hwz with h | h
        · exact (min_le_left _ _).trans (by simp [hs w h])
        · exact (min_le_right _ _).trans (by simp [hs z h])
    have ht := le_antisymm htup htlow
    unfold starConeLeaf
    rw [ht]
    have heq : α + b v - α = b v := by ring
    rw [heq, max_eq_right (hb v)]
  · rw [hs v hv]
    apply starConeLeaf_eq_zero
    simpa [hs v hv] using htlow

/-- Continuity of each actual finite-max threshold coordinate. -/
theorem continuous_starConeThreshold (K : SimpleGraph V) (v : V) :
    Continuous (fun x : V → ℝ => starConeThreshold K x v) := by
  classical
  unfold starConeThreshold
  apply continuous_const.max
  apply Continuous.max
  · apply Continuous.finset_sup'_apply
    intro w _
    by_cases h : w ≠ v ∧ ¬ K.Adj v w
    · simp only [ite_eq_left h]
      exact continuous_apply w
    · simp only [ite_eq_right h]
      exact continuous_const
  · apply Continuous.finset_sup'_apply
    intro wz _
    by_cases h : wz.1 ≠ v ∧ wz.2 ≠ v ∧ wz.1 ≠ wz.2
    · simp only [ite_eq_left h]
      exact (continuous_apply wz.1).min (continuous_apply wz.2)
    · simp only [ite_eq_right h]
      exact continuous_const

theorem continuous_starConeLeaf (K : SimpleGraph V) (v : V) :
    Continuous (fun x : V → ℝ => starConeLeaf K x v) := by
  exact continuous_const.max ((continuous_apply v).sub (continuous_starConeThreshold K v))

open scoped BigOperators

theorem starConeLeaf_sum_nonneg (K : SimpleGraph V) (x : V → ℝ) :
    0 ≤ ∑ v, starConeLeaf K x v := by
  exact Finset.sum_nonneg (fun v _ => starConeLeaf_nonneg K x v)

theorem starConeLeaf_sum_le (K : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) : (∑ v, starConeLeaf K x v) ≤ ∑ v, x v := by
  exact Finset.sum_le_sum (fun v _ => starConeLeaf_le K x v (hx v))

end StarConeScalar
end DaisyRips
