/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CircuitHyperplanes

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The minimum of the cardinalities of the actual circuits.  The empty
circuit family has girth infinity, including a free matroid on an empty ground. -/
def matroidGirth {α : Type*} [Fintype α] (M : Matroid α) : ℕ∞ :=
  (matroidCircuitFinsets M).inf (fun C => (C.card : ℕ∞))

theorem matroidCircuitFinsets_nonempty_iff_dual_rank_pos {α : Type*} [Fintype α]
    (M : Matroid α) :
    (matroidCircuitFinsets M).Nonempty ↔ 0 < M✶.eRank.toNat := by
  constructor
  · rintro ⟨C, hC⟩
    have hp := ((matroidIsCircuit_iff_dual_complement_hyperplane M C).mp
      ((mem_matroidCircuitFinsets M C).mp hC)).2.2
    omega
  · intro hp
    have hpos : M✶.RankPos := by
      constructor
      intro hB
      have hz := hB.encard_eq_eRank
      simp only [Set.encard_empty] at hz
      rw [← hz] at hp
      simp at hp
    let := hpos
    obtain ⟨C, hC⟩ := M.exists_isCircuit
    refine ⟨C.toFinset, (mem_matroidCircuitFinsets M _).mpr ?_⟩
    simpa only [Set.coe_toFinset] using hC

theorem matroidHyperplaneFinsets_nonempty_iff_rank_pos {α : Type*} [Fintype α]
    (N : Matroid α) :
    (matroidHyperplaneFinsets N).Nonempty ↔ 0 < N.eRank.toNat := by
  have h := matroidCircuitFinsets_nonempty_iff_dual_rank_pos N✶
  rw [Matroid.dual_dual] at h
  constructor
  · rintro ⟨H, hH⟩
    have hg := ((mem_matroidHyperplaneFinsets N H).mp hH).2
    omega
  · intro hp
    obtain ⟨C, hC⟩ := h.mpr hp
    have H := (matroidCircuitHyperplaneEquiv N✶) ⟨C, hC⟩
    simpa only [Matroid.dual_dual] using (show (matroidHyperplaneFinsets N✶✶).Nonempty from ⟨H.1, H.2⟩)

theorem matroidGirth_eq_top_iff_no_circuit {α : Type*} [Fintype α]
    (M : Matroid α) :
    matroidGirth M = ⊤ ↔ ∀ C : Set α, ¬ M.IsCircuit C := by
  constructor
  · intro hg C hC
    have hc : C.toFinset ∈ matroidCircuitFinsets M :=
      (mem_matroidCircuitFinsets M _).mpr (by simpa only [Set.coe_toFinset] using hC)
    have hl : matroidGirth M ≤ (C.toFinset.card : ℕ∞) := Finset.inf_le hc
    rw [hg] at hl
    simp at hl
  · intro h
    have he : matroidCircuitFinsets M = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hc
      exact h C ((mem_matroidCircuitFinsets M C).mp hc)
    simp only [matroidGirth, he, Finset.inf_empty]

theorem matroidGirth_eq_top_iff_dual_rank_zero {α : Type*} [Fintype α]
    (M : Matroid α) : matroidGirth M = ⊤ ↔ M✶.eRank = 0 := by
  have hne := matroidCircuitFinsets_nonempty_iff_dual_rank_pos M
  have hz : M✶.eRank.toNat = 0 ↔ M✶.eRank = 0 := by
    rw [← matroidRank_natCast M✶]
    simp
  rw [matroidGirth_eq_top_iff_no_circuit]
  constructor
  · intro h
    apply hz.mp
    by_contra hn
    obtain ⟨C, hC⟩ := hne.mpr (Nat.pos_of_ne_zero hn)
    exact h C ((mem_matroidCircuitFinsets M C).mp hC)
  · intro h C hC
    have hc : (matroidCircuitFinsets M).Nonempty :=
      ⟨C.toFinset, (mem_matroidCircuitFinsets M _).mpr (by simpa only [Set.coe_toFinset] using hC)⟩
    have hp := hne.mp hc
    rw [h] at hp
    simp at hp

theorem matroidGirth_le_circuit_card {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) (hC : M.IsCircuit (C : Set α)) :
    matroidGirth M ≤ (C.card : ℕ∞) :=
  Finset.inf_le ((mem_matroidCircuitFinsets M C).mpr hC)

theorem matroidGirth_pos {α : Type*} [Fintype α] (M : Matroid α) :
    0 < matroidGirth M := by
  apply lt_of_lt_of_le (show (0 : ℕ∞) < 1 by simp)
  apply Finset.le_inf_iff.mpr
  intro C hC
  have hc := ((mem_matroidCircuitFinsets M C).mp hC).nonempty
  have hp : 0 < C.card := Finset.card_pos.mpr (by simpa only [Finset.coe_nonempty] using hc)
  exact_mod_cast hp

/-- The finite girth endpoint follows from the genuine complement equivalence.
The only extra hypothesis is positive dual rank; it derives the nonempty
hyperplane and circuit families rather than assuming an extremizer. -/
theorem matroidGirth_eq_ground_card_sub_max_dual_hyperplane {α : Type*} [Fintype α]
    (M : Matroid α) (hp : 0 < M✶.eRank.toNat) :
    matroidGirth M = ((M.E.toFinset.card -
      (matroidHyperplaneFinsets M✶).sup Finset.card : ℕ) : ℕ∞) := by
  have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
  apply le_antisymm
  · obtain ⟨H, hH, hmax⟩ := Finset.exists_mem_eq_sup
      (matroidHyperplaneFinsets M✶)
      ((matroidHyperplaneFinsets_nonempty_iff_rank_pos M✶).mpr hp) Finset.card
    have hC := ((matroidCircuitHyperplaneEquiv M).symm ⟨H, hH⟩).2
    have hle : matroidGirth M ≤ ((M.E.toFinset \ H).card : ℕ∞) := Finset.inf_le hC
    have hs := matroidHyperplane_subset_ground M✶ H ((mem_matroidHyperplaneFinsets M✶ H).mp hH)
    rw [hg] at hs
    rw [Finset.card_sdiff_of_subset hs] at hle
    rwa [hmax]
  · apply Finset.le_inf_iff.mpr
    intro C hC
    have hc := (mem_matroidCircuitFinsets M C).mp hC
    obtain ⟨hCE, hpC⟩ := (matroidIsCircuit_iff_dual_complement_hyperplane M C).mp hc
    have hh : M.E.toFinset \ C ∈ matroidHyperplaneFinsets M✶ :=
      (mem_matroidHyperplaneFinsets M✶ _).mpr hpC
    have hb := Finset.le_sup (f := Finset.card) hh
    rw [Finset.card_sdiff_of_subset hCE] at hb
    have hcard := Finset.card_le_card hCE
    have hn : M.E.toFinset.card - (matroidHyperplaneFinsets M✶).sup Finset.card ≤ C.card := by omega
    exact_mod_cast hn

theorem matroidCircuitFinsets_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    matroidCircuitFinsets M =
      (matroidRankFlatFinsets M✶ 1).image (fun P => M.E.toFinset \ P) := by
  rw [matroidCircuitFinsets_eq_image_dual_hyperplanes, matroidHyperplaneFinsets_rank_two M✶ hr]

theorem matroidCircuitFinsets_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    matroidCircuitFinsets M =
      (matroidRankFlatFinsets M✶ 2).image (fun H => M.E.toFinset \ H) := by
  rw [matroidCircuitFinsets_eq_image_dual_hyperplanes, matroidHyperplaneFinsets_rank_three M✶ hr]

theorem matroidCircuit_card_eq_dual_hyperplane_card {α : Type*} [Fintype α]
    (M : Matroid α) :
    (matroidCircuitFinsets M).card = (matroidHyperplaneFinsets M✶).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (matroidCircuitHyperplaneEquiv M)

theorem matroidCircuit_card_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    (matroidCircuitFinsets M).card = (matroidRankFlatFinsets M✶ 1).card := by
  rw [matroidCircuit_card_eq_dual_hyperplane_card, matroidHyperplaneFinsets_rank_two M✶ hr]

theorem matroidCircuit_card_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    (matroidCircuitFinsets M).card = (matroidRankFlatFinsets M✶ 2).card := by
  rw [matroidCircuit_card_eq_dual_hyperplane_card, matroidHyperplaneFinsets_rank_three M✶ hr]

private theorem sup_card_eq_const_add_sup {α : Type*} [Fintype α]
    (s : Finset (Finset α)) (h : s.Nonempty) (k : ℕ) (f : Finset α → ℕ)
    (hc : ∀ F ∈ s, F.card = k + f F) :
    s.sup Finset.card = k + s.sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    rw [hc F hF]
    exact Nat.add_le_add_left (Finset.le_sup hF) k
  · obtain ⟨F, hF, hm⟩ := Finset.exists_mem_eq_sup s h f
    rw [hm, ← hc F hF]
    exact Finset.le_sup hF

/-- In rank two, actual hyperplanes are precisely actual rank-one flats,
and each such flat consists of the loops and its genuine parallel class. -/
theorem matroidRankOneFlats_max_card_eq_loops_add_max_class {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 2) :
    (matroidRankFlatFinsets N 1).sup Finset.card = N.loops.toFinset.card +
      (matroidRankFlatFinsets N 1).sup (fun P => (matroidParallelClassOfFlat N P).card) := by
  have hp : 0 < N.eRank.toNat := by simp [hr]
  have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr hp
  rw [matroidHyperplaneFinsets_rank_two N hr] at hne
  apply sup_card_eq_const_add_sup _ hne
  intro P hP
  exact matroidFlat_card_eq_loops_add_nonloop_part N P
    ((mem_matroidRankFlatFinsets N 1 P).mp hP).1

/-- In rank three, an actual rank-two flat is a line, and its nonloop
cardinality is the sum of the actual parallel classes contained in it. -/
theorem matroidRankTwoFlats_max_card_eq_loops_add_max_line_mass {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank = 3) :
    (matroidRankFlatFinsets N 2).sup Finset.card = N.loops.toFinset.card +
      (matroidRankFlatFinsets N 2).sup (matroidLineClassMass N) := by
  have hp : 0 < N.eRank.toNat := by simp [hr]
  have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr hp
  rw [matroidHyperplaneFinsets_rank_three N hr] at hne
  apply sup_card_eq_const_add_sup _ hne
  intro H hH
  exact matroidFlat_card_eq_loops_add_parallelClasses N H
    ((mem_matroidRankFlatFinsets N 2 H).mp hH).1

/-- The usual corank-two parallel-class girth formula, including all loops
of the actual dual and allowing proper grounds in the finite ambient type. -/
theorem matroidGirth_dual_rank_two {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 2) :
    matroidGirth M = ((M.E.toFinset.card - M✶.loops.toFinset.card -
      (matroidRankFlatFinsets M✶ 1).sup
        (fun P => (matroidParallelClassOfFlat M✶ P).card) : ℕ) : ℕ∞) := by
  rw [matroidGirth_eq_ground_card_sub_max_dual_hyperplane M (by simp [hr]),
    matroidHyperplaneFinsets_rank_two M✶ hr,
    matroidRankOneFlats_max_card_eq_loops_add_max_class M✶ hr, Nat.sub_add_eq]

/-- The corank-three line-incidence girth formula.  The line mass is
computed from actual contained parallel classes, with no incidence premise. -/
theorem matroidGirth_dual_rank_three {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) :
    matroidGirth M = ((M.E.toFinset.card - M✶.loops.toFinset.card -
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) : ℕ) : ℕ∞) := by
  rw [matroidGirth_eq_ground_card_sub_max_dual_hyperplane M (by simp [hr]),
    matroidHyperplaneFinsets_rank_three M✶ hr,
    matroidRankTwoFlats_max_card_eq_loops_add_max_line_mass M✶ hr, Nat.sub_add_eq]

/-- A finite girth extremizer is an actual circuit, obtained as the
complement of an actual largest dual hyperplane. -/
theorem matroidGirth_attained_at_dual_hyperplane {α : Type*} [Fintype α]
    (M : Matroid α) (hp : 0 < M✶.eRank.toNat) :
    ∃ H ∈ matroidHyperplaneFinsets M✶,
      (∀ F ∈ matroidHyperplaneFinsets M✶, F.card ≤ H.card) ∧
      M.IsCircuit (M.E.toFinset \ H : Set α) ∧
      matroidGirth M = ((M.E.toFinset \ H).card : ℕ∞) := by
  obtain ⟨H, hH, hmax⟩ := Finset.exists_mem_eq_sup
    (matroidHyperplaneFinsets M✶)
    ((matroidHyperplaneFinsets_nonempty_iff_rank_pos M✶).mpr hp) Finset.card
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro F hF
    rw [← hmax]
    exact Finset.le_sup hF
  · have hc : M.IsCircuit ((M.E.toFinset \ H : Finset α) : Set α) :=
      (mem_matroidCircuitFinsets M _).mp
        (((matroidCircuitHyperplaneEquiv M).symm ⟨H, hH⟩).2)
    simpa only [Finset.coe_sdiff] using hc
  · have hs := matroidHyperplane_subset_ground M✶ H ((mem_matroidHyperplaneFinsets M✶ H).mp hH)
    have hg : M✶.E.toFinset = M.E.toFinset := Set.toFinset_congr M.dual_ground
    rw [hg] at hs
    rw [matroidGirth_eq_ground_card_sub_max_dual_hyperplane M hp, hmax,
      Finset.card_sdiff_of_subset hs]

end

end DaisyRips
