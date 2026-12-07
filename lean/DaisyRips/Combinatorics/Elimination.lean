/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Core
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open Finset Set
open SimpleGraph

namespace DaisyRips

/-- A natural-number rank is a perfect-elimination certificate when every pair
of later neighbors of a vertex are adjacent.  Injectivity makes the rank a
linear elimination order on a finite vertex set. -/
def IsPerfectEliminationRank {V : Type*} (G : SimpleGraph V) (r : V → ℕ) : Prop :=
  Function.Injective r ∧
    ∀ ⦃v x y : V⦄,
      G.Adj v x → G.Adj v y →
      r v < r x → r v < r y →
      x ≠ y → G.Adj x y

/-- A finite graph has a perfect-elimination rank if its vertices admit an
injective ranking satisfying the later-neighbor clique condition. -/
def HasPerfectEliminationRank {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ r : V → ℕ, IsPerfectEliminationRank G r

/-- Rank all vertices outside the clique part first, then all vertices inside
it.  Within each part we use an arbitrary `Fintype.equivFin` enumeration. -/
noncomputable def splitRank {V : Type*} [Fintype V]
    (C : Set V) : V → ℕ := by
  classical
  let I := {x : V // x ∉ C}
  let K := {x : V // x ∈ C}
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let nI : ℕ := Fintype.card I
  exact fun x =>
    if hx : x ∈ C then
      nI + (eK ⟨x, hx⟩ : ℕ)
    else
      (eI ⟨x, hx⟩ : ℕ)

/-- Vertices outside the clique part receive ranks strictly below the size of
that outside part. -/
theorem splitRank_lt_cut {V : Type*} [Fintype V]
    (C : Set V) {x : V} (hx : x ∉ C) :
    splitRank C x < Nat.card {x : V // x ∉ C} := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [splitRank, dite_eq_right hx]
  exact (Fintype.equivFin {x : V // x ∉ C} ⟨x, hx⟩).isLt

/-- Vertices in the clique part receive ranks at or above the cut. -/
theorem cut_le_splitRank {V : Type*} [Fintype V]
    (C : Set V) {x : V} (hx : x ∈ C) :
    Nat.card {x : V // x ∉ C} ≤ splitRank C x := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp [splitRank, hx]

/-- The split ranking is injective. -/
theorem splitRank_injective {V : Type*} [Fintype V]
    (C : Set V) : Function.Injective (splitRank C) := by
  classical
  intro x y hxy
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · have hfin :
        Fintype.equivFin {x : V // x ∈ C} ⟨x, hx⟩ =
          Fintype.equivFin {x : V // x ∈ C} ⟨y, hy⟩ := by
      apply Fin.ext
      simp [splitRank, hx, hy] at hxy
      omega
    have hsub : (⟨x, hx⟩ : {x : V // x ∈ C}) = ⟨y, hy⟩ :=
      (Fintype.equivFin {x : V // x ∈ C}).injective hfin
    exact congrArg Subtype.val hsub
  · have hxge := cut_le_splitRank C hx
    have hylt := splitRank_lt_cut C hy
    omega
  · have hxlt := splitRank_lt_cut C hx
    have hyge := cut_le_splitRank C hy
    omega
  · have hfin :
        Fintype.equivFin {x : V // x ∉ C} ⟨x, hx⟩ =
          Fintype.equivFin {x : V // x ∉ C} ⟨y, hy⟩ := by
      apply Fin.ext
      simpa [splitRank, hx, hy] using hxy
    have hsub : (⟨x, hx⟩ : {x : V // x ∉ C}) = ⟨y, hy⟩ :=
      (Fintype.equivFin {x : V // x ∉ C}).injective hfin
    exact congrArg Subtype.val hsub

-- Keep the named clique hypothesis for callers using the split-partition statement.
set_option linter.unusedVariables false in
/-- In a split graph, every later neighbor in `splitRank` belongs to the clique
part of the split partition. -/
theorem later_neighbor_mem_split_clique {V : Type*} [Fintype V]
    {G : SimpleGraph V} {C : Set V}
    (hC : G.IsClique C) (hI : G.IsIndepSet Cᶜ)
    {v x : V} (hvx : G.Adj v x)
    (hlater : splitRank C v < splitRank C x) :
    x ∈ C := by
  classical
  by_contra hx
  by_cases hv : v ∈ C
  · have hvge := cut_le_splitRank C hv
    have hxlt := splitRank_lt_cut C hx
    omega
  · have hvcompl : v ∈ Cᶜ := by simpa using hv
    have hxcompl : x ∈ Cᶜ := by simpa using hx
    have hnot : ¬ G.Adj v x := hI hvcompl hxcompl hvx.ne
    exact hnot hvx

/-- Every finite split graph admits a perfect-elimination rank.

This is the formal graph-theoretic certificate behind the usual statement that
finite split graphs are chordal.  The ranking first eliminates the independent
part and then the clique part. -/
theorem IsSplit.hasPerfectEliminationRank {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : IsSplit G) :
    HasPerfectEliminationRank G := by
  classical
  rcases h with ⟨C, hC, hI⟩
  refine ⟨splitRank C, splitRank_injective C, ?_⟩
  intro v x y hvx hvy hvxRank hvyRank hxy
  have hxC : x ∈ C := later_neighbor_mem_split_clique hC hI hvx hvxRank
  have hyC : y ∈ C := later_neighbor_mem_split_clique hC hI hvy hvyRank
  exact hC hxC hyC hxy

/-- The auxiliary graph attached to a finite-coordinate downset has an explicit
perfect-elimination certificate. -/
theorem auxGraph_hasPerfectEliminationRank
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    HasPerfectEliminationRank (auxGraph D S) :=
  (auxGraph_isSplit hdown hS).hasPerfectEliminationRank

end DaisyRips
