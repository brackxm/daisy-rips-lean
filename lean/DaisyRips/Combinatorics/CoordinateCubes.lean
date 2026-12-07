/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Core
import Mathlib.Data.Finset.Powerset

open Finset
open scoped Classical

namespace DaisyRips

/-- The vertices of a coordinate cube with top vertex `S` and varying
coordinates `T ⊆ S` form the interval from `S \ T` to `S`. -/
def coordinateCubeVertices {α : Type*} [DecidableEq α] (S T : Finset α) :
    Set (Finset α) :=
  {A | S \ T ⊆ A ∧ A ⊆ S}

/-- Coordinate cubes contained in the family, expressed by their unique top
vertex and varying coordinate set. -/
noncomputable def coordinateCubes {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) (k : ℕ) : Finset (Σ _ : Finset α, Finset α) :=
  (univ.sigma fun S : Finset α => S.powersetCard k).filter
    fun p => coordinateCubeVertices p.1 p.2 ⊆ D

theorem mem_coordinateCubes {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} {k : ℕ} {S T : Finset α} :
    (⟨S, T⟩ : Σ _ : Finset α, Finset α) ∈ coordinateCubes D k ↔
      T ⊆ S ∧ T.card = k ∧ coordinateCubeVertices S T ⊆ D := by
  simp [coordinateCubes, and_assoc]

theorem coordinateCubeVertices_subset_iff {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (S T : Finset α) :
    coordinateCubeVertices S T ⊆ D ↔ S ∈ D := by
  constructor
  · intro h
    exact h ⟨sdiff_subset, Finset.Subset.rfl⟩
  · intro h A hA
    exact hD h hA.2

theorem coordinateCubes_eq_sigma {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (k : ℕ) :
    coordinateCubes D k = D.toFinset.sigma fun S => S.powersetCard k := by
  ext ⟨S, T⟩
  rw [mem_coordinateCubes, coordinateCubeVertices_subset_iff hD]
  simp [and_assoc, and_left_comm, and_comm]

theorem coordinateCubes_card {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (k : ℕ) :
    (coordinateCubes D k).card = ∑ S ∈ D.toFinset, S.card.choose k := by
  rw [coordinateCubes_eq_sigma hD, Finset.card_sigma]
  simp

/-- In the full cube, first choose the varying coordinates and then the
fixed coordinates that are set to one. -/
theorem coordinateCubes_card_univ {α : Type*} [DecidableEq α] [Fintype α] (k : ℕ) :
    (coordinateCubes (Set.univ : Set (Finset α)) k).card =
      (Fintype.card α).choose k * 2 ^ (Fintype.card α - k) := by
  let F : Finset (Σ _ : Finset α, Finset α) :=
    ((univ : Finset α).powersetCard k).sigma fun T => ((univ : Finset α) \ T).powerset
  have hcard : (coordinateCubes (Set.univ : Set (Finset α)) k).card = F.card := by
    apply Finset.card_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩)
    · rintro ⟨S, T⟩ hp
      obtain ⟨_, hT, _⟩ := mem_coordinateCubes.mp hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)⟩
    · rintro ⟨S, T⟩ hST ⟨P, Q⟩ hPQ he
      have hT : T = Q := congrArg Sigma.fst he
      subst Q
      have hsdiff : S \ T = P \ T := congrArg (fun p : Σ _ : Finset α, Finset α => p.2) he
      have hST' := (mem_coordinateCubes.mp hST).1
      have hPT' := (mem_coordinateCubes.mp hPQ).1
      have hSP := congrArg (fun R : Finset α => R ∪ T) hsdiff
      rw [Finset.sdiff_union_of_subset hST', Finset.sdiff_union_of_subset hPT'] at hSP
      simp [hSP]
    · rintro ⟨T, B⟩ hp
      obtain ⟨hT, hB⟩ := Finset.mem_sigma.mp hp
      have hTB := Finset.mem_powerset.mp hB
      refine ⟨⟨B ∪ T, T⟩, mem_coordinateCubes.mpr
        ⟨Finset.subset_union_right, (Finset.mem_powersetCard.mp hT).2, Set.subset_univ _⟩, ?_⟩
      have he : (B ∪ T) \ T = B := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, or_and_right, and_not_self, or_false,
          and_iff_left_iff_imp]
        exact fun hx => (Finset.mem_sdiff.mp (hTB hx)).2
      simp [he]
  rw [hcard, Finset.card_sigma]
  calc
    ∑ T ∈ (univ : Finset α).powersetCard k, ((univ : Finset α) \ T).powerset.card =
        ∑ _T ∈ (univ : Finset α).powersetCard k, 2 ^ (Fintype.card α - k) := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ T),
            (Finset.mem_powersetCard.mp hT).2, Finset.card_univ]
    _ = _ := by simp

end DaisyRips
