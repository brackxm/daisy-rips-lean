/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GInvariant
import DaisyRips.Matroid.NullityOneSlices
import DaisyRips.Matroid.TutteDuality

open Finset
open scoped Classical Matroid

namespace DaisyRips

/-- The diagonal mixed coefficient contributed by a split constraint is one.
Use `a` for its corank and `b` for its nullity. Its mixed contribution at
`(p,q)` counts the choices inside and outside the constrained set. -/
def splitConstraintMixedCoefficient (n r : ℕ) (pq ab : ℕ × ℕ) : ℤ :=
  if pq.1 ≤ ab.1 ∧ pq.2 ≤ ab.2 then
    ((r - ab.1 + ab.2).choose (r - ab.1 + pq.2) : ℤ) *
      (n - (r - ab.1 + ab.2)).choose (ab.1 - pq.1)
  else 0

@[simp]
theorem splitConstraintMixedCoefficient_diagonal (n r : ℕ) (a : ℕ × ℕ) :
    splitConstraintMixedCoefficient n r a a = 1 := by
  simp [splitConstraintMixedCoefficient]

/-- The mixed-coefficient array uniquely determines the multiplicities of
split constraints on any finite parameter set. A largest parameter at
which the multiplicities differ cannot receive any other contribution
from a parameter at which they differ. -/
theorem splitConstraintMultiplicities_eq_of_mixedCoefficients_eq
    (n r : ℕ) (parameters : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℤ)
    (h : ∀ a ∈ parameters,
      ∑ b ∈ parameters, f b * splitConstraintMixedCoefficient n r a b =
        ∑ b ∈ parameters, g b * splitConstraintMixedCoefficient n r a b) :
    ∀ a ∈ parameters, f a = g a := by
  classical
  intro a ha
  by_contra hne
  let different := parameters.filter fun b => f b ≠ g b
  have hnonempty : different.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hne⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image different (fun p => p.1 + p.2) hnonempty
  have hb' := Finset.mem_filter.mp hb
  have hzero : (∑ c ∈ parameters, (f c - g c) * splitConstraintMixedCoefficient n r b c) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h _ hb'.1, sub_self]
  rw [Finset.sum_eq_single_of_mem b hb'.1] at hzero
  · exact hb'.2 (sub_eq_zero.mp (by simpa using hzero))
  · intro c hc hcb
    by_cases hfg : f c = g c
    · simp [hfg]
    · have hle := hmax c (Finset.mem_filter.mpr ⟨hc, hfg⟩)
      have hn : ¬ (b.1 ≤ c.1 ∧ b.2 ≤ c.2) := by
        intro hh
        apply hcb
        apply Prod.ext <;> omega
      simp [splitConstraintMixedCoefficient, hn]

/-- The three invariants in the class corollary depend on the G-invariant. -/
theorem finiteMatroidInvariants_eq_of_GInvariant_eq {α β : Type} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (h : finiteMatroidGInvariant M = finiteMatroidGInvariant N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  ⟨finiteMatroidNullityOneProfile_eq_of_GInvariant_eq M N h,
    finiteMatroidCircuitPolynomial_eq_of_GInvariant_eq M N h,
    finiteMatroidSphereCount_eq_of_GInvariant_eq M N h⟩

/-- The coefficient of `x^rank * y` in the shifted ordinary Tutte polynomial
counts the loops. -/
theorem matroidTutteShiftedCoeff_rank_one_eq_loops_card
    {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTutteShiftedCoeff M M.eRank.toNat 1 = (M.loops.toFinset.card : ℤ) := by
  rw [matroidTutteShiftedCoeff_eq_card]
  have hs : (M.E.toFinset.powerset.filter fun S =>
      M.eRank.toNat - matroidFinsetRank M S = M.eRank.toNat ∧
        S.card - matroidFinsetRank M S = 1) =
      M.loops.toFinset.image (fun a => {a}) := by
    ext S
    constructor
    · intro hS
      obtain ⟨hSub, hCorank, hNullity⟩ := Finset.mem_filter.mp hS
      have hR : matroidFinsetRank M S = 0 := by
        have := matroidFinsetRank_le_rank M S
        omega
      have hCard : S.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hCard
      refine Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr ?_, rfl⟩
      have ha : a ∈ M.E := by simpa using Finset.mem_powerset.mp hSub
      rcases M.isLoop_or_isNonloop a ha with hl | hn
      · exact hl
      · have hR' : matroidFinsetRank M ({a} : Finset α) = 1 := by
          simpa using (matroidFinsetRank_eq_card_iff M {a}).2 (by simpa using hn.indep)
        exact (Nat.zero_ne_one (hR.symm.trans hR')).elim
    · intro hS
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS
      have hl : M.IsLoop a := Set.mem_toFinset.mp ha
      have hR : matroidFinsetRank M ({a} : Finset α) = 0 := by
        simp [matroidFinsetRank, hl.eRk_eq]
      simp [hl.mem_ground, hR]
  rw [hs, Finset.card_image_of_injective _]
  exact fun a b h => Finset.singleton_inj.mp h

private theorem loop_card_eq_of_tutte_eq {γ δ : Type*} [Fintype γ] [Fintype δ] (P : Matroid γ) (Q : Matroid δ)
    (hPQ : matroidTuttePolynomial P = matroidTuttePolynomial Q) :
    P.loops.toFinset.card = Q.loops.toFinset.card := by
  have hr := matroidRank_eq_of_tutte_eq P Q hPQ
  have he : matroidTutteShiftedCoeff P P.eRank.toNat 1 = matroidTutteShiftedCoeff Q Q.eRank.toNat 1 := by
    simp only [matroidTutteShiftedCoeff, hr, hPQ]
  simpa only [matroidTutteShiftedCoeff_rank_one_eq_loops_card, Int.natCast_inj] using he

/-- Ordinary Tutte equality determines loop and coloop counts independently
of the relabeling of a finite ground set. -/
theorem matroid_loop_coloop_cards_eq_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    M.loops.toFinset.card = N.loops.toFinset.card ∧
      M.coloops.toFinset.card = N.coloops.toFinset.card := by
  refine ⟨loop_card_eq_of_tutte_eq M N hT, ?_⟩
  apply loop_card_eq_of_tutte_eq M✶ N✶
  rw [matroidTuttePolynomial_dual, matroidTuttePolynomial_dual, hT]

end DaisyRips
