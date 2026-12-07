/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankFive.Loss

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

def matroidRankOneRealValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℝ) (P : Finset α) : ℝ := v (matroidNonloopMass N P)
def matroidRankTwoRealValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℝ) (L : Finset α) : ℝ :=
  v (matroidNonloopMass N L) - ∑ P ∈ matroidFlatsBelow N 1 L, matroidRankOneRealValue N v P
def matroidRankThreeRealValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℝ) (F : Finset α) : ℝ :=
  v (matroidNonloopMass N F) - (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneRealValue N v P) -
    ∑ L ∈ matroidFlatsBelow N 2 F, matroidRankTwoRealValue N v L

def matroidThroughRankTwoRealValue {α : Type*} [Fintype α] (N : Matroid α) (v : ℕ → ℝ) : ℝ :=
  (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneRealValue N v P) +
    ∑ L ∈ matroidRankFlatFinsets N 2, matroidRankTwoRealValue N v L
def matroidThroughRankThreeRealValue {α : Type*} [Fintype α] (N : Matroid α) (v : ℕ → ℝ) : ℝ :=
  matroidThroughRankTwoRealValue N v +
    ∑ F ∈ matroidRankFlatFinsets N 3, matroidRankThreeRealValue N v F

def matroidRankFourRealValue {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℝ) (H : Finset α) : ℝ :=
  v (matroidNonloopMass N H) - (∑ P ∈ matroidFlatsBelow N 1 H, matroidRankOneRealValue N v P) -
    (∑ L ∈ matroidFlatsBelow N 2 H, matroidRankTwoRealValue N v L) -
    ∑ F ∈ matroidFlatsBelow N 3 H, matroidRankThreeRealValue N v F

def matroidThroughRankFourRealValue {α : Type*} [Fintype α] (N : Matroid α) (v : ℕ → ℝ) : ℝ :=
  matroidThroughRankThreeRealValue N v +
    ∑ H ∈ matroidRankFlatFinsets N 4, matroidRankFourRealValue N v H

theorem matroidRankTwoRealValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℝ) (a b : ℝ) (L : Finset α) :
    matroidRankTwoRealValue N (fun t => a*v t+b*w t) L =
      a*matroidRankTwoRealValue N v L+b*matroidRankTwoRealValue N w L := by
  simp only [matroidRankTwoRealValue,matroidRankOneRealValue,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidRankThreeRealValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℝ) (a b : ℝ) (F : Finset α) :
    matroidRankThreeRealValue N (fun t => a*v t+b*w t) F =
      a*matroidRankThreeRealValue N v F+b*matroidRankThreeRealValue N w F := by
  simp only [matroidRankThreeRealValue,matroidRankOneRealValue,matroidRankTwoRealValue_linear,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankThreeRealValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℝ) (a b : ℝ) :
    matroidThroughRankThreeRealValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankThreeRealValue N v+b*matroidThroughRankThreeRealValue N w := by
  simp only [matroidThroughRankThreeRealValue,matroidThroughRankTwoRealValue,matroidRankOneRealValue,
    matroidRankTwoRealValue_linear,matroidRankThreeRealValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidRankFourRealValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℝ) (a b : ℝ) (F : Finset α) :
    matroidRankFourRealValue N (fun t => a*v t+b*w t) F =
      a*matroidRankFourRealValue N v F+b*matroidRankFourRealValue N w F := by
  simp only [matroidRankFourRealValue,matroidRankOneRealValue,matroidRankTwoRealValue_linear,
    matroidRankThreeRealValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem matroidThroughRankFourRealValue_linear {α : Type*} [Fintype α] (N : Matroid α)
    (v w : ℕ → ℝ) (a b : ℝ) :
    matroidThroughRankFourRealValue N (fun t => a*v t+b*w t) =
      a*matroidThroughRankFourRealValue N v+b*matroidThroughRankFourRealValue N w := by
  simp only [matroidThroughRankFourRealValue,matroidThroughRankThreeRealValue_linear,
    matroidRankFourRealValue_linear,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

@[simp] theorem matroidRankOneRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) (F : Finset α) :
    matroidRankOneRealValue N (fun t=>(v t:ℝ)) F=(matroidRankOneValue N v F:ℝ) := by
  rfl

@[simp] theorem matroidRankTwoRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) (F : Finset α) :
    matroidRankTwoRealValue N (fun t=>(v t:ℝ)) F=(matroidRankTwoValue N v F:ℝ) := by
  simp only [matroidRankTwoRealValue,matroidRankTwoValue,matroidRankOneRealValue_ratCast,Rat.cast_sub,Rat.cast_sum]

@[simp] theorem matroidRankThreeRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) (F : Finset α) :
    matroidRankThreeRealValue N (fun t=>(v t:ℝ)) F=(matroidRankThreeValue N v F:ℝ) := by
  simp only [matroidRankThreeRealValue,matroidRankThreeValue,matroidRankOneRealValue_ratCast,matroidRankTwoRealValue_ratCast,Rat.cast_sub,Rat.cast_sum]

@[simp] theorem matroidRankFourRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) (F : Finset α) :
    matroidRankFourRealValue N (fun t=>(v t:ℝ)) F=(matroidRankFourValue N v F:ℝ) := by
  simp only [matroidRankFourRealValue,matroidRankFourValue,matroidRankOneRealValue_ratCast,matroidRankTwoRealValue_ratCast,matroidRankThreeRealValue_ratCast,Rat.cast_sub,Rat.cast_sum]

@[simp] theorem matroidThroughRankTwoRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) :
    matroidThroughRankTwoRealValue N (fun t=>(v t:ℝ))=(matroidThroughRankTwoValue N v:ℝ) := by
  simp only [matroidThroughRankTwoRealValue,matroidThroughRankTwoValue,matroidRankOneRealValue_ratCast,matroidRankTwoRealValue_ratCast,Rat.cast_add,Rat.cast_sum]

@[simp] theorem matroidThroughRankThreeRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) :
    matroidThroughRankThreeRealValue N (fun t=>(v t:ℝ))=(matroidThroughRankThreeValue N v:ℝ) := by
  simp only [matroidThroughRankThreeRealValue,matroidThroughRankThreeValue,matroidThroughRankTwoRealValue_ratCast,matroidRankThreeRealValue_ratCast,Rat.cast_add,Rat.cast_sum]

@[simp] theorem matroidThroughRankFourRealValue_ratCast {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ→ℚ) :
    matroidThroughRankFourRealValue N (fun t=>(v t:ℝ))=(matroidThroughRankFourValue N v:ℝ) := by
  simp only [matroidThroughRankFourRealValue,matroidThroughRankFourValue,matroidThroughRankThreeRealValue_ratCast,matroidRankFourRealValue_ratCast,Rat.cast_add,Rat.cast_sum]

theorem matroidRankCover_real_sum_mass {α : Type*} [Fintype α] (N : Matroid α)
    (G F : Finset α) (hF : N.IsFlat (F : Set α)) (r : ℕ)
    (hG : G ∈ matroidFlatsBelow N r F) :
    (∑ L ∈ (matroidFlatsBelow N (r+1) F).filter (fun L => G ⊆ L),
      ((matroidNonloopMass N L : ℝ) - matroidNonloopMass N G)) =
      (matroidNonloopMass N F : ℝ) - matroidNonloopMass N G := by
  obtain ⟨hG,hGF⟩ := Finset.mem_filter.mp hG
  obtain ⟨hGf,hGr⟩ := (mem_matroidRankFlatFinsets N r G).mp hG
  have hf (L : Finset α) (hL : L ∈ (matroidFlatsBelow N (r+1) F).filter (fun L => G ⊆ L)) :
      (matroidNonloopMass N L:ℝ) - matroidNonloopMass N G = ((L \ G).card : ℝ) := by
    obtain ⟨hL,hGL⟩ := Finset.mem_filter.mp hL
    have hLf := ((mem_matroidRankFlatFinsets N (r+1) L).mp (Finset.mem_filter.mp hL).1).1
    rw [← Nat.cast_sub (matroidNonloopMass_mono N hGL),
      matroidNonloopMass_sub_eq_card_sdiff N G L hGf hLf hGL]
  rw [Finset.sum_congr rfl hf, ← Nat.cast_sum, matroidRankCover_sum_card_sdiff N G F hGf hF hGF r hGr,
    ← matroidNonloopMass_sub_eq_card_sdiff N G F hGf hF hGF,
    Nat.cast_sub (matroidNonloopMass_mono N hGF)]

/-- Incidence cancellation in an arbitrary ambient flat: every element
outside a lower flat is allocated to its unique one-rank extension. -/
theorem matroidRankCover_real_weighted_incidence {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F : Set α)) (r : ℕ) (v : Finset α → ℝ) :
    (∑ L ∈ matroidFlatsBelow N (r+1) F, ∑ G ∈ matroidFlatsBelow N r L,
      ((matroidNonloopMass N L : ℝ) - matroidNonloopMass N G) * v G) =
      ∑ G ∈ matroidFlatsBelow N r F,
        ((matroidNonloopMass N F : ℝ) - matroidNonloopMass N G) * v G := by
  calc
    _ = ∑ L ∈ matroidFlatsBelow N (r+1) F,
        ∑ G ∈ (matroidFlatsBelow N r F).filter (fun G => G ⊆ L),
          ((matroidNonloopMass N L : ℝ) - matroidNonloopMass N G) * v G := by
      apply Finset.sum_congr rfl
      intro L hL
      have hLF := (Finset.mem_filter.mp hL).2
      congr 1
      ext G
      simp only [matroidFlatsBelow, Finset.mem_filter]
      constructor
      · rintro ⟨hG,hGL⟩
        exact ⟨⟨hG,Finset.Subset.trans hGL hLF⟩,hGL⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    _ = _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro G hG
      rw [← Finset.sum_filter, ← Finset.sum_mul, matroidRankCover_real_sum_mass N G F hF r hG]

theorem matroidRankCover_real_global_incidence {α : Type*} [Fintype α] (N : Matroid α)
    (r : ℕ) (v : Finset α → ℝ) :
    (∑ L ∈ matroidRankFlatFinsets N (r+1), ∑ G ∈ matroidFlatsBelow N r L,
      ((matroidNonloopMass N L : ℝ) - matroidNonloopMass N G) * v G) =
      ∑ G ∈ matroidRankFlatFinsets N r,
        ((matroidNonloopMass N N.E.toFinset : ℝ) - matroidNonloopMass N G) * v G := by
  simpa only [matroidFlatsBelow_ground] using
    matroidRankCover_real_weighted_incidence N N.E.toFinset (matroidGround_isFlat_finset N) r v

def matroidMassRealChord (A : ℕ) (B : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  (((t:ℝ)/A)*B-v t)/((A:ℝ)-t)

theorem matroidMassRealChord_repr (A : ℕ) (B : ℝ) (v : ℕ → ℝ) (t : ℕ)
    (h : t ≠ A ∨ v A = B) (hA : 0 < A) :
    v t = (t:ℝ)/A*B - ((A:ℝ)-t)*matroidMassRealChord A B v t := by
  by_cases he : t=A
  · subst t
    have hAc : (A:ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    rcases h with h | h
    · exact (h rfl).elim
    simp [h,hAc]
  · have h0 : (A:ℝ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm he)
    unfold matroidMassRealChord
    field_simp
    ring

private theorem matroidRankOne_real_chord_sum {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : N.IsFlat (F:Set α))
    (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1,
      v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidFlatsBelow N 1 F, matroidRankOneRealValue N v P) =
      (matroidNonloopMass N F:ℝ)/A*B -
      ∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℝ)-matroidNonloopMass N P)*matroidRankOneRealValue N k P := by
  have hmass : (matroidNonloopMass N F:ℝ) =
      ∑ P ∈ matroidFlatsBelow N 1 F, (matroidNonloopMass N P:ℝ) := by
    exact_mod_cast matroidNonloopMass_eq_sum_points N F hF
  unfold matroidRankOneRealValue
  unfold matroidFlatsBelow at *
  rw [Finset.sum_congr rfl (fun P hP => hv P (Finset.mem_filter.mp hP).1),
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hmass]

theorem matroidRankTwoRealValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (L : Finset α) (hL : L ∈ matroidRankFlatFinsets N 2)
    (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ F, (F ∈ matroidRankFlatFinsets N 1 ∨ F ∈ matroidRankFlatFinsets N 2) →
      v (matroidNonloopMass N F) =
        (matroidNonloopMass N F:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N F)*k (matroidNonloopMass N F)) :
    matroidRankTwoRealValue N v L =
      (∑ P ∈ matroidFlatsBelow N 1 L,
        ((matroidNonloopMass N L:ℝ)-matroidNonloopMass N P)*matroidRankOneRealValue N k P) -
      ((A:ℝ)-matroidNonloopMass N L)*matroidRankTwoRealValue N k L := by
  have hf := ((mem_matroidRankFlatFinsets N 2 L).mp hL).1
  have h := matroidRankOne_real_chord_sum N L hf A B v k (fun P hP => hv P (Or.inl hP))
  unfold matroidRankTwoRealValue
  rw [h, hv L (Or.inr hL), mul_sub, Finset.mul_sum]
  simp only [matroidRankOneRealValue]
  have hs : (∑ P ∈ matroidFlatsBelow N 1 L,
      (((A:ℝ)-matroidNonloopMass N L)*k (matroidNonloopMass N P) +
      ((matroidNonloopMass N L:ℝ)-matroidNonloopMass N P)*k (matroidNonloopMass N P))) =
        ∑ P ∈ matroidFlatsBelow N 1 L, ((A:ℝ)-matroidNonloopMass N P)*k (matroidNonloopMass N P) := by
    apply Finset.sum_congr rfl
    intro P hP
    ring
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem matroidRankThreeRealValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 3)
    (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 3 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankThreeRealValue N v F =
      (∑ L ∈ matroidFlatsBelow N 2 F,
        ((matroidNonloopMass N F:ℝ)-matroidNonloopMass N L)*matroidRankTwoRealValue N k L) -
      ((A:ℝ)-matroidNonloopMass N F)*matroidRankThreeRealValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 3 F).mp hF).1
  have h := matroidRankOne_real_chord_sum N F hf A B v k (fun P hP => hv P 1 (by decide) (by decide) hP)
  have h2 (L : Finset α) (hL : L ∈ matroidFlatsBelow N 2 F) := matroidRankTwoRealValue_chord N L
    (Finset.mem_filter.mp hL).1 A B v k (by
      intro G hg
      rcases hg with h1 | h2
      · exact hv G 1 (by decide) (by decide) h1
      · exact hv G 2 (by decide) (by decide) h2)
  unfold matroidRankThreeRealValue
  rw [h, hv F 3 (by decide) (by decide) hF, Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib, matroidRankCover_real_weighted_incidence N F hf 1]
  simp only [mul_sub, Finset.mul_sum]
  have hp :
      (∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℝ)-matroidNonloopMass N P)*matroidRankOneRealValue N k P)
      = (∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℝ)-matroidNonloopMass N F)*matroidRankOneRealValue N k P) +
        ∑ P ∈ matroidFlatsBelow N 1 F,
          ((matroidNonloopMass N F:ℝ)-matroidNonloopMass N P)*matroidRankOneRealValue N k P := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro P hP
    ring
  have hl :
      (∑ L ∈ matroidFlatsBelow N 2 F, ((A:ℝ)-matroidNonloopMass N L)*matroidRankTwoRealValue N k L)
      = (∑ L ∈ matroidFlatsBelow N 2 F, ((A:ℝ)-matroidNonloopMass N F)*matroidRankTwoRealValue N k L) +
        ∑ L ∈ matroidFlatsBelow N 2 F,
          ((matroidNonloopMass N F:ℝ)-matroidNonloopMass N L)*matroidRankTwoRealValue N k L := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L hL
    ring
  rw [hp,hl]
  simp only [matroidRankOneRealValue]
  ring

private theorem matroidGlobalPoint_real_chord_sum {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1,
      v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidRankFlatFinsets N 1, matroidRankOneRealValue N v P) =
      (matroidNonloopMass N N.E.toFinset:ℝ)/A*B -
      ∑ P ∈ matroidRankFlatFinsets N 1, ((A:ℝ)-matroidNonloopMass N P)*matroidRankOneRealValue N k P := by
  simpa only [matroidFlatsBelow_ground] using
    matroidRankOne_real_chord_sum N N.E.toFinset (matroidGround_isFlat_finset N) A B v k hv

theorem matroidThroughRankTwoRealValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ F, (F ∈ matroidRankFlatFinsets N 1 ∨ F ∈ matroidRankFlatFinsets N 2) →
      v (matroidNonloopMass N F) =
        (matroidNonloopMass N F:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N F)*k (matroidNonloopMass N F)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℝ)
    matroidThroughRankTwoRealValue N v = m/A*B + (m-A)*(∑ P ∈ matroidRankFlatFinsets N 1,
      matroidRankOneRealValue N k P) - ∑ L ∈ matroidRankFlatFinsets N 2,
        ((A:ℝ)-matroidNonloopMass N L)*matroidRankTwoRealValue N k L := by
  dsimp only
  unfold matroidThroughRankTwoRealValue
  rw [matroidGlobalPoint_real_chord_sum N A B v k (fun P hP => hv P (Or.inl hP)),
    Finset.sum_congr rfl (fun L hL => matroidRankTwoRealValue_chord N L hL A B v k hv),
    Finset.sum_sub_distrib, matroidRankCover_real_global_incidence N 1]
  simp_rw [Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

/-- Exact telescoping cancellation from planes to lines on the actual ground. -/
theorem matroidThroughRankThreeRealValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 3 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℝ)
    matroidThroughRankThreeRealValue N v = m/A*B + (m-A)*matroidThroughRankTwoRealValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 3,
        ((A:ℝ)-matroidNonloopMass N F)*matroidRankThreeRealValue N k F := by
  dsimp only
  unfold matroidThroughRankThreeRealValue
  have hv2 G (hg : G ∈ matroidRankFlatFinsets N 1 ∨ G ∈ matroidRankFlatFinsets N 2) :=
    hg.elim (hv G 1 (by decide) (by decide)) (hv G 2 (by decide) (by decide))
  rw [matroidThroughRankTwoRealValue_chord N A B v k hv2,
    Finset.sum_congr rfl (fun F hF => matroidRankThreeRealValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib, matroidRankCover_real_global_incidence N 2]
  unfold matroidThroughRankTwoRealValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

theorem matroidRankFourRealValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 4)
    (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 4 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidRankFourRealValue N v F =
      (∑ P ∈ matroidFlatsBelow N 3 F,
        ((matroidNonloopMass N F:ℝ)-matroidNonloopMass N P)*matroidRankThreeRealValue N k P) -
      ((A:ℝ)-matroidNonloopMass N F)*matroidRankFourRealValue N k F := by
  have hf := ((mem_matroidRankFlatFinsets N 4 F).mp hF).1
  have h1 := matroidRankOne_real_chord_sum N F hf A B v k
    (fun P hP => hv P 1 (by decide) (by decide) hP)
  have h2 (L : Finset α) (hL : L ∈ matroidFlatsBelow N 2 F) :=
    matroidRankTwoRealValue_chord N L (Finset.mem_filter.mp hL).1 A B v k (by
      intro G hg
      exact hg.elim (hv G 1 (by decide) (by decide)) (hv G 2 (by decide) (by decide)))
  have h3 (P : Finset α) (hP : P ∈ matroidFlatsBelow N 3 F) :=
    matroidRankThreeRealValue_chord N P (Finset.mem_filter.mp hP).1 A B v k
      (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG)
  unfold matroidRankFourRealValue
  rw [h1,hv F 4 (by decide) (by decide) hF,
    Finset.sum_congr rfl h2,Finset.sum_sub_distrib,
    matroidRankCover_real_weighted_incidence N F hf 1,
    Finset.sum_congr rfl h3,Finset.sum_sub_distrib,
    matroidRankCover_real_weighted_incidence N F hf 2]
  have split (r : ℕ) (q : Finset α → ℝ) :
      (∑ G ∈ matroidFlatsBelow N r F, ((A:ℝ)-matroidNonloopMass N G)*q G) =
      ((A:ℝ)-matroidNonloopMass N F)*(∑ G ∈ matroidFlatsBelow N r F,q G) +
        ∑ G ∈ matroidFlatsBelow N r F,
          ((matroidNonloopMass N F:ℝ)-matroidNonloopMass N G)*q G := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    ring
  rw [split 1,split 2,split 3]
  simp only [matroidRankOneRealValue]
  ring

/-- The third incidence cancellation in the corank-five loss proof. -/
theorem matroidThroughRankFourRealValue_chord {α : Type*} [Fintype α]
    (N : Matroid α) (A : ℕ) (B : ℝ) (v k : ℕ → ℝ)
    (hv : ∀ G r, 1 ≤ r → r ≤ 4 → G ∈ matroidRankFlatFinsets N r →
      v (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℝ)/A*B - ((A:ℝ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℝ)
    matroidThroughRankFourRealValue N v = m/A*B + (m-A)*matroidThroughRankThreeRealValue N k -
      ∑ F ∈ matroidRankFlatFinsets N 4,
        ((A:ℝ)-matroidNonloopMass N F)*matroidRankFourRealValue N k F := by
  dsimp only
  unfold matroidThroughRankFourRealValue
  rw [matroidThroughRankThreeRealValue_chord N A B v k
    (fun G r hr₁ hr₂ hG => hv G r hr₁ (by omega) hG),
    Finset.sum_congr rfl (fun F hF => matroidRankFourRealValue_chord N F hF A B v k hv),
    Finset.sum_sub_distrib,matroidRankCover_real_global_incidence N 3]
  unfold matroidThroughRankThreeRealValue
  simp_rw [mul_add,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  ring

def matroidRealBooleanBeta (n : ℕ) : ℝ := (matroidBooleanBeta n:ℝ)
def matroidRealFlatContribution (n a : ℕ) : ℝ := (matroidFlatContribution n a:ℝ)
def matroidRealNonemptyChoice (t : ℕ) : ℝ := (matroidNonemptyChoice t:ℝ)
def matroidCorankFiveRealTail {α : Type*} [Fintype α] (M : Matroid α) : ℝ := (matroidCorankFiveTail M:ℝ)
def matroidCorankFiveRealPotential {α : Type*} [Fintype α] (M : Matroid α) (t : ℕ) : ℝ :=
  (matroidCorankFivePotential M t:ℝ)

theorem matroidSphereLoss_dual_rank_five_real_split {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=5) :
    matroidRealBooleanBeta M.E.toFinset.card -
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℝ) ≤
      matroidRealFlatContribution M.E.toFinset.card M✶.loops.toFinset.card +
      matroidThroughRankFourRealValue M✶ (matroidCorankFiveRealPotential M) +
      matroidCorankFiveRealTail M*matroidThroughRankThreeRealValue M✶ matroidRealNonemptyChoice := by
  change (matroidBooleanBeta M.E.toFinset.card:ℝ)-
      (explicitGlobalSphereCount (matroidIndependenceFamily M):ℝ) ≤
    (matroidFlatContribution M.E.toFinset.card M✶.loops.toFinset.card:ℝ)+
      matroidThroughRankFourRealValue M✶ (fun t=>(matroidCorankFivePotential M t:ℝ))+
      (matroidCorankFiveTail M:ℝ)*matroidThroughRankThreeRealValue M✶ (fun t=>(matroidNonemptyChoice t:ℝ))
  rw [matroidThroughRankFourRealValue_ratCast,matroidThroughRankThreeRealValue_ratCast]
  exact_mod_cast matroidSphereLoss_dual_rank_five_split M hr

/-- Three successive incidence cancellations reduce the actual rank-five
loss to class values. The unproved sign inputs remain explicit. -/
theorem matroidSphereLoss_dual_rank_five_real_chord_upper {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank=5) (K H K₀ : ℝ)
    (hfour : let A:=matroidCorankFiveCap M
      let v:=matroidCorankFiveRealPotential M
      let k:=matroidMassRealChord A (v A) v
      ∀ F ∈ matroidRankFlatFinsets M✶ 4, matroidNonloopMass M✶ F<A →
        0≤matroidRankFourRealValue M✶ k F)
    (hthree : let A:=matroidCorankFiveCap M
      let v:=matroidCorankFiveRealPotential M
      let k:=matroidMassRealChord A (v A) v
      let h:=matroidMassRealChord A K k
      let k₀:=matroidMassRealChord A (matroidRealNonemptyChoice A) matroidRealNonemptyChoice
      ∀ F ∈ matroidRankFlatFinsets M✶ 3,
        0≤matroidRankThreeRealValue M✶ h F ∧ 0≤matroidRankThreeRealValue M✶ k₀ F)
    (htwo : let A:=matroidCorankFiveCap M
      let v:=matroidCorankFiveRealPotential M
      let k:=matroidMassRealChord A (v A) v
      let h:=matroidMassRealChord A K k
      let j:=matroidMassRealChord A H h
      let k₀:=matroidMassRealChord A (matroidRealNonemptyChoice A) matroidRealNonemptyChoice
      let h₀:=matroidMassRealChord A K₀ k₀
      ∀ L ∈ matroidRankFlatFinsets M✶ 2,
        0≤matroidRankTwoRealValue M✶ j L ∧ 0≤matroidRankTwoRealValue M✶ h₀ L) :
    let N := M✶
    let A := matroidCorankFiveCap M
    let m := (matroidNonloopMass N N.E.toFinset : ℝ)
    let g := m-A
    let v := matroidCorankFiveRealPotential M
    let k := matroidMassRealChord A (v A) v
    let h := matroidMassRealChord A K k
    let j := matroidMassRealChord A H h
    let k₀ := matroidMassRealChord A (matroidRealNonemptyChoice A) matroidRealNonemptyChoice
    let h₀ := matroidMassRealChord A K₀ k₀
    matroidRealBooleanBeta M.E.toFinset.card - (explicitGlobalSphereCount (matroidIndependenceFamily M):ℝ) ≤
      matroidRealFlatContribution M.E.toFinset.card N.loops.toFinset.card +
      m/A*(v A+g*K+g^2*H) + g^3*(∑ P ∈ matroidRankFlatFinsets N 1,matroidRankOneRealValue N j P) +
      matroidCorankFiveRealTail M*(m/A*(matroidRealNonemptyChoice A+g*K₀) +
        g^2*(∑ P ∈ matroidRankFlatFinsets N 1,matroidRankOneRealValue N h₀ P)) := by
  dsimp only at hfour hthree htwo ⊢
  let N := M✶
  let A := matroidCorankFiveCap M
  let m := (matroidNonloopMass N N.E.toFinset:ℝ)
  let g := m-A
  let v := matroidCorankFiveRealPotential M
  let k := matroidMassRealChord A (v A) v
  let h := matroidMassRealChord A K k
  let j := matroidMassRealChord A H h
  let w := matroidRealNonemptyChoice
  let k₀ := matroidMassRealChord A (w A) w
  let h₀ := matroidMassRealChord A K₀ k₀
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
    change (A:ℝ) ≤ (matroidNonloopMass N N.E.toFinset:ℝ)
    exact_mod_cast hm_nat)
  have hProper (r : ℕ) (hl : r≤3) (L : Finset α) (hL : L∈matroidRankFlatFinsets N r) :
      matroidNonloopMass N L<A := by
    have hB := matroidRankFive_flat_mass_add_rank_gap_le_cap N hr r (by omega) L hL
    change matroidNonloopMass N L + (4-r) ≤ A at hB
    omega
  have repr (B : ℝ) (f : ℕ→ℝ) (G : Finset α) (r : ℕ) (hr₃ : r≤3)
      (hG : G∈matroidRankFlatFinsets N r) :
      f (matroidNonloopMass N G) =
        (matroidNonloopMass N G:ℝ)/A*B -
        ((A:ℝ)-matroidNonloopMass N G)*matroidMassRealChord A B f (matroidNonloopMass N G) :=
    matroidMassRealChord_repr A B f _ (Or.inl (hProper r hr₃ G hG).ne) hA
  have t₄ := matroidThroughRankFourRealValue_chord N A (v A) v k (by
    intro G r _ _ _
    apply matroidMassRealChord_repr _ _ _ _ (Or.inr rfl) hA)
  have t₃ := matroidThroughRankThreeRealValue_chord N A K k h
    (fun G r _ hr₃ hG => repr K k G r hr₃ hG)
  have t₃w := matroidThroughRankThreeRealValue_chord N A (w A) w k₀
    (fun G r _ hr₃ hG => repr (w A) w G r hr₃ hG)
  have t₂ := matroidThroughRankTwoRealValue_chord N A H h j (by
    intro G hG
    exact hG.elim (repr H h G 1 (by decide)) (repr H h G 2 (by decide)))
  have t₂w := matroidThroughRankTwoRealValue_chord N A K₀ k₀ h₀ (by
    intro G hG
    exact hG.elim (repr K₀ k₀ G 1 (by decide)) (repr K₀ k₀ G 2 (by decide)))
  dsimp only at t₄ t₃ t₃w t₂ t₂w
  have pos4 : 0 ≤ ∑ F ∈ matroidRankFlatFinsets N 4,
      ((A:ℝ)-matroidNonloopMass N F)*matroidRankFourRealValue N k F := by
    apply Finset.sum_nonneg
    intro F hF
    have hcap : matroidNonloopMass N F≤A := Finset.le_sup hF
    rcases hcap.lt_or_eq with hh | hh
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hh.le)) (hfour F hF hh)
    · rw [hh]
      simp
  have pos3 (f : ℕ→ℝ)
      (hf : ∀ F∈matroidRankFlatFinsets N 3,0≤matroidRankThreeRealValue N f F) :
      0 ≤ ∑ F ∈ matroidRankFlatFinsets N 3,
        ((A:ℝ)-matroidNonloopMass N F)*matroidRankThreeRealValue N f F := by
    apply Finset.sum_nonneg
    intro F hF
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hProper 3 le_rfl F hF).le)) (hf F hF)
  have pos2 (f : ℕ→ℝ)
      (hf : ∀ L∈matroidRankFlatFinsets N 2,0≤matroidRankTwoRealValue N f L) :
      0 ≤ ∑ L ∈ matroidRankFlatFinsets N 2,
        ((A:ℝ)-matroidNonloopMass N L)*matroidRankTwoRealValue N f L := by
    apply Finset.sum_nonneg
    intro L hL
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hProper 2 (by decide) L hL).le)) (hf L hL)
  have b₂ : matroidThroughRankTwoRealValue N h ≤ m/A*H+g*∑ P∈matroidRankFlatFinsets N 1,
      matroidRankOneRealValue N j P := by
    have hp := pos2 j (fun L hL => (htwo L hL).1)
    change matroidThroughRankTwoRealValue N h = m/A*H+g*(_)-_ at t₂
    linarith only [t₂,hp]
  have b₂w : matroidThroughRankTwoRealValue N k₀ ≤ m/A*K₀+g*∑ P∈matroidRankFlatFinsets N 1,
      matroidRankOneRealValue N h₀ P := by
    have hp := pos2 h₀ (fun L hL => (htwo L hL).2)
    change matroidThroughRankTwoRealValue N k₀ = m/A*K₀+g*(_)-_ at t₂w
    linarith only [t₂w,hp]
  have b₃ : matroidThroughRankThreeRealValue N k ≤
      m/A*K+g*(m/A*H+g*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneRealValue N j P) := by
    have hp := pos3 h (fun F hF => (hthree F hF).1)
    change matroidThroughRankThreeRealValue N k = m/A*K+g*matroidThroughRankTwoRealValue N h-_ at t₃
    rw [t₃]
    exact (sub_le_self _ hp).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b₂ hm))
  have b₃w : matroidThroughRankThreeRealValue N w ≤
      m/A*(w A+g*K₀)+g^2*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneRealValue N h₀ P := by
    have hp := pos3 k₀ (fun F hF => (hthree F hF).2)
    change matroidThroughRankThreeRealValue N w = m/A*w A+g*matroidThroughRankTwoRealValue N k₀-_ at t₃w
    rw [t₃w]
    exact ((sub_le_self _ hp).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left b₂w hm))).trans_eq (by ring)
  have b₄ : matroidThroughRankFourRealValue N v ≤
      m/A*(v A+g*K+g^2*H)+g^3*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneRealValue N j P := by
    change matroidThroughRankFourRealValue N v = m/A*v A+g*matroidThroughRankThreeRealValue N k-_ at t₄
    rw [t₄]
    exact ((sub_le_self _ pos4).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left b₃ hm))).trans_eq (by ring)
  have hc : 0≤matroidCorankFiveRealTail M := by unfold matroidCorankFiveRealTail matroidCorankFiveTail; positivity
  exact (matroidSphereLoss_dual_rank_five_real_split M hr).trans
    (add_le_add (add_le_add le_rfl b₄) (mul_le_mul_of_nonneg_left b₃w hc) |>.trans_eq (by
      change matroidRealFlatContribution M.E.toFinset.card N.loops.toFinset.card +
          (m/A*(v A+g*K+g^2*H)+g^3*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneRealValue N j P) +
          matroidCorankFiveRealTail M*(m/A*(w A+g*K₀)+g^2*∑ P∈matroidRankFlatFinsets N 1,matroidRankOneRealValue N h₀ P) = _
      ring))

theorem matroidRankTwoRealValue_scale {α : Type*} [Fintype α] (N : Matroid α)
    (c : ℝ) (v : ℕ→ℝ) (F : Finset α) :
    matroidRankTwoRealValue N (fun t=>c*v t) F=c*matroidRankTwoRealValue N v F := by
  simpa only [zero_mul,add_zero] using matroidRankTwoRealValue_linear N v (fun _=>0) c 0 F

theorem matroidRankThreeRealValue_scale {α : Type*} [Fintype α] (N : Matroid α)
    (c : ℝ) (v : ℕ→ℝ) (F : Finset α) :
    matroidRankThreeRealValue N (fun t=>c*v t) F=c*matroidRankThreeRealValue N v F := by
  simpa only [zero_mul,add_zero] using matroidRankThreeRealValue_linear N v (fun _=>0) c 0 F

theorem matroidRankFourRealValue_scale {α : Type*} [Fintype α] (N : Matroid α)
    (c : ℝ) (v : ℕ→ℝ) (F : Finset α) :
    matroidRankFourRealValue N (fun t=>c*v t) F=c*matroidRankFourRealValue N v F := by
  simpa only [zero_mul,add_zero] using matroidRankFourRealValue_linear N v (fun _=>0) c 0 F

theorem matroidMassRealChord_scale (A : ℕ) (c B : ℝ) (v : ℕ→ℝ) :
    matroidMassRealChord A (c*B) (fun t=>c*v t)=fun t=>c*matroidMassRealChord A B v t := by
  funext t
  unfold matroidMassRealChord
  ring

end
end DaisyRips
