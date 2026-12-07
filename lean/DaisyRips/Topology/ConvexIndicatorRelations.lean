/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Signed relations of compact convex sets

On the real line, the jump at each left endpoint detects a nonempty closed
interval. Slicing by the first coordinate and applying this interval argument
passes a pointwise indicator relation to the projection in one fewer dimension.
-/

open Finset Set
open scoped Classical

namespace DaisyRips

noncomputable section

private theorem exists_left_sample (E : Finset ℝ) (x : ℝ) :
    ∃ y < x, ∀ z ∈ E, z < x → z < y := by
  let L := E.filter (· < x)
  by_cases h : L.Nonempty
  · have hm := Finset.mem_filter.mp (L.max'_mem h)
    obtain ⟨y, hay, hyx⟩ := exists_between hm.2
    exact ⟨y, hyx, fun z hz hzx =>
      (L.le_max' z (Finset.mem_filter.mpr ⟨hz, hzx⟩)).trans_lt hay⟩
  · refine ⟨x - 1, sub_lt_self _ zero_lt_one, fun z hz hzx => ?_⟩
    exact (h ⟨z, Finset.mem_filter.mpr ⟨hz, hzx⟩⟩).elim

private theorem sum_nonempty_Icc_eq_zero {ι : Type*} (s : Finset ι) (w : ι → ℤ)
    (a b : ι → ℝ)
    (h : ∀ x : ℝ, (∑ i ∈ s, if x ∈ Set.Icc (a i) (b i) then w i else 0) = 0) :
    (∑ i ∈ s, if a i ≤ b i then w i else 0) = 0 := by
  let E := s.image a ∪ s.image b
  choose y hy hE using exists_left_sample E
  have hjump (i : ι) (hi : i ∈ s) (x : ℝ) :
      (if x ∈ Set.Icc (a i) (b i) then w i else 0) -
        (if y x ∈ Set.Icc (a i) (b i) then w i else 0) =
        if x = a i ∧ a i ≤ b i then w i else 0 := by
    have hia : a i ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)
    have hib : b i ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem b hi)
    by_cases hxa : x = a i
    · subst x
      simp [(hy (a i)).not_ge]
    · have hleft : a i ≤ y x ↔ a i ≤ x :=
        ⟨fun hle => hle.trans (hy x).le, fun hle =>
          (hE x _ hia (lt_of_le_of_ne hle (Ne.symm hxa))).le⟩
      have hright : y x ≤ b i ↔ x ≤ b i :=
        ⟨fun hle => le_of_not_gt (fun hlt => (hE x _ hib hlt).not_ge hle),
          fun hle => (hy x).le.trans hle⟩
      simp [Set.mem_Icc, hleft, hright, hxa]
  have hcount (i : ι) (hi : i ∈ s) :
      (∑ x ∈ E, if x = a i ∧ a i ≤ b i then w i else 0) =
        if a i ≤ b i then w i else 0 := by
    have hia : a i ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)
    by_cases hab : a i ≤ b i <;> simp [hab, hia]
  calc
    _ = ∑ i ∈ s, ∑ x ∈ E, if x = a i ∧ a i ≤ b i then w i else 0 :=
      Finset.sum_congr rfl fun i hi => (hcount i hi).symm
    _ = ∑ x ∈ E, ∑ i ∈ s, if x = a i ∧ a i ≤ b i then w i else 0 :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      calc
        _ = ∑ i ∈ s, ((if x ∈ Set.Icc (a i) (b i) then w i else 0) -
            (if y x ∈ Set.Icc (a i) (b i) then w i else 0)) :=
          Finset.sum_congr rfl fun i hi => (hjump i hi x).symm
        _ = 0 := by rw [Finset.sum_sub_distrib, h x, h (y x), sub_zero]

private theorem compact_convex_eq_Icc (C : Set ℝ) (hc : IsCompact C) (hv : Convex ℝ C) :
    ∃ a b : ℝ, C = Set.Icc a b := by
  rcases C.eq_empty_or_nonempty with h | h
  · exact ⟨1, 0, h.trans (Set.Icc_eq_empty (by norm_num)).symm⟩
  obtain ⟨a, ha⟩ := hc.exists_isLeast h
  obtain ⟨b, hb⟩ := hc.exists_isGreatest h
  exact ⟨a, b, Set.Subset.antisymm (fun x hx => ⟨ha.2 hx, hb.2 hx⟩)
    (hv.ordConnected.out ha.1 hb.1)⟩

private theorem sum_nonempty_real_eq_zero {ι : Type*} (s : Finset ι) (w : ι → ℤ)
    (C : ι → Set ℝ) (hc : ∀ i, IsCompact (C i)) (hv : ∀ i, Convex ℝ (C i))
    (h : ∀ x : ℝ, (∑ i ∈ s, if x ∈ C i then w i else 0) = 0) :
    (∑ i ∈ s, if (C i).Nonempty then w i else 0) = 0 := by
  choose a b hab using fun i => compact_convex_eq_Icc (C i) (hc i) (hv i)
  simpa only [hab, Set.nonempty_Icc] using sum_nonempty_Icc_eq_zero s w a b (by simpa only [hab] using h)

/-- A finite signed relation among indicators of compact convex sets in a real
coordinate space also holds for their nonemptiness indicators. -/
theorem sum_nonempty_compact_convex_eq_zero_fin {ι : Type*} (d : ℕ)
    (s : Finset ι) (w : ι → ℤ) (C : ι → Set (Fin d → ℝ))
    (hc : ∀ i, IsCompact (C i)) (hv : ∀ i, Convex ℝ (C i))
    (h : ∀ x, (∑ i ∈ s, if x ∈ C i then w i else 0) = 0) :
    (∑ i ∈ s, if (C i).Nonempty then w i else 0) = 0 := by
  induction d with
  | zero =>
    have he (i : ι) : (C i).Nonempty ↔ (0 : Fin 0 → ℝ) ∈ C i :=
      ⟨fun ⟨x, hx⟩ => Subsingleton.elim x 0 ▸ hx, fun hx => ⟨0, hx⟩⟩
    simpa only [he] using h 0
  | succ d ih =>
    let tail : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      LinearMap.pi fun j => LinearMap.proj j.succ
    let head : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    have htail : Continuous tail := continuous_pi fun _ => continuous_apply _
    have hhead : Continuous head := continuous_apply _
    let P (i : ι) := tail '' C i
    let slice (u : Fin d → ℝ) (i : ι) := head '' (C i ∩ tail ⁻¹' {u})
    have hslice (u : Fin d → ℝ) (i : ι) (x : ℝ) :
        x ∈ slice u i ↔ Fin.cons x u ∈ C i := by
      change (∃ z, z ∈ C i ∩ tail ⁻¹' {u} ∧ head z = x) ↔ _
      constructor
      · rintro ⟨z, ⟨hz, hu⟩, hx⟩
        change Fin.tail z = u at hu
        change z 0 = x at hx
        rwa [← hx, ← hu, Fin.cons_self_tail]
      · intro hx
        refine ⟨Fin.cons x u, ⟨hx, ?_⟩, ?_⟩
        · change Fin.tail (Fin.cons (α := fun _ => ℝ) x u) = u
          exact Fin.tail_cons (α := fun _ => ℝ) x u
        · change Fin.cons (α := fun _ => ℝ) x u 0 = x
          exact Fin.cons_zero (α := fun _ => ℝ) x u
    have hnonempty (u : Fin d → ℝ) (i : ι) : (slice u i).Nonempty ↔ u ∈ P i := by
      change (head '' (C i ∩ tail ⁻¹' {u})).Nonempty ↔ _
      rw [Set.image_nonempty]
      rfl
    have hproj (u : Fin d → ℝ) : (∑ i ∈ s, if u ∈ P i then w i else 0) = 0 := by
      simp_rw [← hnonempty]
      apply sum_nonempty_real_eq_zero s w (slice u)
      · intro i
        exact ((hc i).inter_right (isClosed_singleton.preimage htail)).image hhead
      · intro i
        exact ((hv i).inter ((convex_singleton u).linear_preimage tail)).linear_image head
      · intro x
        simpa only [hslice] using h (Fin.cons x u)
    simpa only [P, Set.image_nonempty] using
      ih P (fun i => (hc i).image htail) (fun i => (hv i).linear_image tail) hproj

/-- Nonemptiness respects signed indicator relations in any finite real coordinate space. -/
theorem sum_nonempty_compact_convex_eq_zero {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (C : ι → Set (α → ℝ))
    (hc : ∀ i, IsCompact (C i)) (hv : ∀ i, Convex ℝ (C i))
    (h : ∀ x, (∑ i ∈ s, if x ∈ C i then w i else 0) = 0) :
    (∑ i ∈ s, if (C i).Nonempty then w i else 0) = 0 := by
  let e := Fintype.equivFin α
  let f : (α → ℝ) →ₗ[ℝ] (Fin (Fintype.card α) → ℝ) :=
    LinearMap.pi fun j => LinearMap.proj (e.symm j)
  have hf : Continuous f := continuous_pi fun _ => continuous_apply _
  have hf' : Function.Bijective f := (Equiv.arrowCongr e (Equiv.refl ℝ)).bijective
  have hp (x : α → ℝ) (i : ι) : f x ∈ f '' C i ↔ x ∈ C i :=
    ⟨fun ⟨y, hy, he⟩ => hf'.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  simpa only [Set.image_nonempty] using
    sum_nonempty_compact_convex_eq_zero_fin (Fintype.card α) s w (fun i => f '' C i)
      (fun i => (hc i).image hf) (fun i => (hv i).linear_image f) (by
        intro u
        obtain ⟨x, rfl⟩ := hf'.surjective u
        simpa only [hp] using h x)

end
end DaisyRips
