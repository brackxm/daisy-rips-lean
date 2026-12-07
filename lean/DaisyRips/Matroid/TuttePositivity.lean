/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.TutteDeletionContraction

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The actual integer rank polynomial admits natural coefficients. The
witness is built by induction on the actual ground cardinality, using the
proved deletion-contraction branches rather than assuming positivity. -/
theorem matroidTuttePolynomial_exists_natLift {α : Type*} [Fintype α]
    (M : Matroid α) :
    ∃ P : MvPolynomial Bool ℕ,
      MvPolynomial.map (Nat.castRingHom ℤ) P = matroidTuttePolynomial M := by
  have H : ∀ n (N : Matroid α), N.E.toFinset.card = n →
      ∃ P : MvPolynomial Bool ℕ,
        MvPolynomial.map (Nat.castRingHom ℤ) P = matroidTuttePolynomial N := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro N hn
      by_cases hE : N.E.toFinset = ∅
      · have hg : N.E = ∅ := by
          rw [← Set.coe_toFinset N.E, hE, Finset.coe_empty]
        have hN : N = Matroid.emptyOn α := Matroid.ground_eq_empty_iff.mp hg
        refine ⟨1, ?_⟩
        rw [hN, matroidTuttePolynomial_emptyOn, map_one]
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have heg : e ∈ N.E := Set.mem_toFinset.mp he
        have hd : (N ＼ {e}).E.toFinset.card < n := by
          rw [matroidDeleteElem_groundFinset, Finset.sdiff_singleton_eq_erase]
          rw [← hn]
          exact Finset.card_erase_lt_of_mem he
        have hc : (N ／ {e}).E.toFinset.card < n := by
          rw [matroidContractElem_groundFinset, Finset.sdiff_singleton_eq_erase]
          rw [← hn]
          exact Finset.card_erase_lt_of_mem he
        obtain ⟨D, hD⟩ := ih _ hd (N ＼ {e}) rfl
        by_cases hl : N.IsLoop e
        · refine ⟨MvPolynomial.X true * D, ?_⟩
          rw [map_mul, MvPolynomial.map_X, hD]
          exact (matroidTuttePolynomial_loop N e hl).symm
        · obtain ⟨C, hC⟩ := ih _ hc (N ／ {e}) rfl
          by_cases hcol : N.IsColoop e
          · refine ⟨MvPolynomial.X false * C, ?_⟩
            rw [map_mul, MvPolynomial.map_X, hC]
            exact (matroidTuttePolynomial_coloop N e hcol).symm
          · refine ⟨D + C, ?_⟩
            rw [map_add, hD, hC]
            exact (matroidTuttePolynomial_delete_contraction N e heg hl hcol).symm
  exact H _ M rfl

/-- The constant term of a nonempty matroid's Tutte polynomial vanishes. -/
theorem matroidTuttePolynomial_constantCoeff_of_nonempty {α : Type*} [Fintype α]
    (M : Matroid α) (hM : M.E.Nonempty) : (matroidTuttePolynomial M).coeff 0 = 0 := by
  classical
  rw [← MvPolynomial.constantCoeff_eq]
  induction hn : M.E.toFinset.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    obtain ⟨e, he⟩ := hM
    by_cases hl : M.IsLoop e
    · simp [matroidTuttePolynomial_loop M e hl, MvPolynomial.constantCoeff_X]
    by_cases hc : M.IsColoop e
    · simp [matroidTuttePolynomial_coloop M e hc, MvPolynomial.constantCoeff_X]
    have hne : (M.E \ {e}).Nonempty := by
      by_contra h
      have hE : M.E = {e} := by
        ext x
        constructor
        · intro hx
          by_contra hn
          exact h ⟨x, hx, hn⟩
        · simpa only [Set.mem_singleton_iff] using fun (h : x = e) => h.symm ▸ he
      apply hc
      have hI := ((Matroid.not_isLoop_iff he).mp hl).indep
      apply Matroid.isColoop_iff_forall_mem_isBase.mpr
      intro B hB
      have hsub : B ⊆ {e} := hB.subset_ground.trans_eq hE
      by_contra hb
      have hEmpty : B = ∅ := by
        ext x
        refine ⟨fun hx => (hb ((Set.mem_singleton_iff.mp (hsub hx)) ▸ hx)).elim, False.elim⟩
      have heB := hB.eq_of_subset_indep hI (by simp [hEmpty])
      exact hb (heB ▸ Set.mem_singleton e)
    rw [matroidTuttePolynomial_delete_contraction M e he hl hc, map_add]
    have hd : (M.E.toFinset.erase e).card < n := hn ▸ Finset.card_erase_lt_of_mem (Set.mem_toFinset.mpr he)
    rw [ih _ (by rwa [matroidDeleteElem_groundFinset, Finset.sdiff_singleton_eq_erase]) _
        (by rwa [Matroid.delete_ground]) rfl,
      ih _ (by rwa [matroidContractElem_groundFinset, Finset.sdiff_singleton_eq_erase]) _
        (by rwa [Matroid.contract_ground]) rfl, add_zero]

/-- A natural-coefficient realization of the actual rank-defined polynomial. -/
def matroidTutteNatPolynomial {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial Bool ℕ := Classical.choose (matroidTuttePolynomial_exists_natLift M)

theorem matroidTutteNatPolynomial_map_int {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial.map (Nat.castRingHom ℤ) (matroidTutteNatPolynomial M) =
      matroidTuttePolynomial M :=
  Classical.choose_spec (matroidTuttePolynomial_exists_natLift M)

/-- Every monomial coefficient is nonnegative, including zero coefficients
outside the support. No strict-positivity assertion is made. -/
theorem matroidTuttePolynomial_coeff_nonneg {α : Type*} [Fintype α]
    (M : Matroid α) (d : Bool →₀ ℕ) :
    0 ≤ (matroidTuttePolynomial M).coeff d := by
  rw [← matroidTutteNatPolynomial_map_int M, MvPolynomial.coeff_map]
  exact Nat.cast_nonneg _

/-- Restricting a loopless matroid to a set that contains a basis can only
decrease Tutte coefficients. Each omitted element is an ordinary deletion. -/
theorem matroidTuttePolynomial_coeff_restrict_le_of_base {α : Type*} [Fintype α]
    (M : Matroid α) (R B : Set α) (hR : R ⊆ M.E) (hB : M.IsBase B) (hBR : B ⊆ R)
    (hloop : ∀ x ∈ M.E, M.IsNonloop x) (m : Bool →₀ ℕ) :
    (matroidTuttePolynomial (M ↾ R)).coeff m ≤ (matroidTuttePolynomial M).coeff m := by
  classical
  induction hn : (M.E \ R).ncard using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases h : M.E ⊆ R
    · rw [hR.antisymm h, M.restrict_ground_eq_self]
    obtain ⟨x, hx, hxR⟩ := Set.not_subset.mp h
    let D := M ＼ ({x} : Set α)
    have hDR : R ⊆ D.E := fun y hy => ⟨hR hy, fun h => hxR (h ▸ hy)⟩
    have hDB : D.IsBase B := by
      change (M ＼ {x}).IsBase B
      rw [Matroid.delete_eq_restrict, Matroid.isBase_restrict_iff]
      exact hB.isBasis_of_subset Set.sdiff_subset (hBR.trans hDR)
    have hsmall : (D.E \ R).ncard < n := by
      change ((M ＼ {x}).E \ R).ncard < n
      have hComm : (M.E \ {x}) \ R = (M.E \ R) \ {x} := by
        ext y
        simp only [Set.mem_sdiff]
        tauto
      have hxDiff : x ∈ M.E \ R := ⟨hx, hxR⟩
      rw [Matroid.delete_ground, hComm, Set.ncard_sdiff_singleton_of_mem hxDiff]
      have hpos := (Set.ncard_pos (s := M.E \ R)).mpr ⟨x, hx, hxR⟩
      omega
    have hD (y : α) (hy : y ∈ D.E) : D.IsNonloop y := by
      apply (Matroid.not_isLoop_iff hy).mp
      intro hl
      change (M ＼ {x}).IsLoop y at hl
      rw [Matroid.delete_eq_restrict, Matroid.restrict_isLoop_iff] at hl
      exact hl.2.elim (hloop y hy.1).not_isLoop (fun hh => hh hy.1)
    have hRes : D ↾ R = M ↾ R := by
      change (M ＼ {x}) ↾ R = M ↾ R
      rw [Matroid.delete_eq_restrict, M.restrict_restrict_eq (show R ⊆ M.E \ {x} from hDR)]
    have hle := ih _ hsmall D hDR hDB hD rfl
    rw [hRes] at hle
    rw [matroidTuttePolynomial_delete_contraction M x hx (hloop x hx).not_isLoop
      (fun hc => hxR (hBR (hc.mem_of_isBase hB))), AddMonoidAlgebra.coeff_add]
    exact hle.trans (le_add_of_nonneg_right (matroidTuttePolynomial_coeff_nonneg _ _))

theorem matroidTutteNatPolynomial_coeff_cast {α : Type*} [Fintype α]
    (M : Matroid α) (d : Bool →₀ ℕ) :
    ((matroidTutteNatPolynomial M).coeff d : ℤ) = (matroidTuttePolynomial M).coeff d := by
  rw [← matroidTutteNatPolynomial_map_int M, MvPolynomial.coeff_map]
  rfl

/-- The natural model does not depend on induction or witness choices. -/
theorem matroidTutteNatPolynomial_unique {α : Type*} [Fintype α]
    (M : Matroid α) (P : MvPolynomial Bool ℕ)
    (hP : MvPolynomial.map (Nat.castRingHom ℤ) P = matroidTuttePolynomial M) :
    P = matroidTutteNatPolynomial M :=
  MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    (hP.trans (matroidTutteNatPolynomial_map_int M).symm)

theorem matroidTutteNatPolynomial_emptyOn {α : Type*} [Fintype α] :
    matroidTutteNatPolynomial (Matroid.emptyOn α) = 1 := by
  symm
  apply matroidTutteNatPolynomial_unique
  rw [map_one, matroidTuttePolynomial_emptyOn]

theorem matroidTutteNatPolynomial_delete_contraction {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    matroidTutteNatPolynomial M = matroidTutteNatPolynomial (M ＼ {e}) +
      matroidTutteNatPolynomial (M ／ {e}) := by
  symm
  apply matroidTutteNatPolynomial_unique
  rw [map_add, matroidTutteNatPolynomial_map_int, matroidTutteNatPolynomial_map_int]
  exact (matroidTuttePolynomial_delete_contraction M e he hl hc).symm

theorem matroidTutteNatPolynomial_loop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsLoop e) :
    matroidTutteNatPolynomial M = MvPolynomial.X true * matroidTutteNatPolynomial (M ＼ {e}) := by
  symm
  apply matroidTutteNatPolynomial_unique
  rw [map_mul, MvPolynomial.map_X, matroidTutteNatPolynomial_map_int]
  exact (matroidTuttePolynomial_loop M e he).symm

theorem matroidTutteNatPolynomial_coloop {α : Type*} [Fintype α]
    (M : Matroid α) (e : α) (he : M.IsColoop e) :
    matroidTutteNatPolynomial M = MvPolynomial.X false * matroidTutteNatPolynomial (M ／ {e}) := by
  symm
  apply matroidTutteNatPolynomial_unique
  rw [map_mul, MvPolynomial.map_X, matroidTutteNatPolynomial_map_int]
  exact (matroidTuttePolynomial_coloop M e he).symm

/-- The polynomial is nonzero even on empty ground. -/
theorem matroidTuttePolynomial_ne_zero {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTuttePolynomial M ≠ 0 := by
  intro h
  have he := matroidTuttePolynomial_eval_two_two M
  rw [h, map_zero] at he
  exact (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) he.symm

theorem matroidTutteNatPolynomial_ne_zero {α : Type*} [Fintype α] (M : Matroid α) :
    matroidTutteNatPolynomial M ≠ 0 := by
  intro h
  apply matroidTuttePolynomial_ne_zero M
  rw [← matroidTutteNatPolynomial_map_int M, h, map_zero]

/-- Strict positivity is asserted only for monomials in the actual support. -/
theorem matroidTuttePolynomial_coeff_pos_of_mem_support {α : Type*} [Fintype α]
    (M : Matroid α) (d : Bool →₀ ℕ) (hd : d ∈ (matroidTuttePolynomial M).support) :
    0 < (matroidTuttePolynomial M).coeff d := by
  have hn := matroidTuttePolynomial_coeff_nonneg M d
  have hne := MvPolynomial.mem_support_iff.mp hd
  omega

/-- Every evaluation at nonnegative integer coordinates is nonnegative. -/
theorem matroidTuttePolynomial_eval_nonneg {α : Type*} [Fintype α]
    (M : Matroid α) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M) := by
  have hv (b : Bool) : 0 ≤ cond b y x := by cases b <;> assumption
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_nonneg
  intro d hd
  apply mul_nonneg (matroidTuttePolynomial_coeff_nonneg M d)
  apply Finset.prod_nonneg
  intro b hb
  exact pow_nonneg (hv b) _

/-- The nonzero polynomial evaluates strictly positively when both integer
coordinates are positive, including empty ground. -/
theorem matroidTuttePolynomial_eval_pos {α : Type*} [Fintype α]
    (M : Matroid α) (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    0 < MvPolynomial.eval (fun b => cond b y x) (matroidTuttePolynomial M) := by
  have hv (b : Bool) : 0 < cond b y x := by cases b <;> assumption
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_pos'
  · intro d hd
    apply mul_nonneg (matroidTuttePolynomial_coeff_nonneg M d)
    apply Finset.prod_nonneg
    intro b hb
    exact pow_nonneg (hv b).le _
  · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr (matroidTuttePolynomial_ne_zero M)
    refine ⟨d, hd, mul_pos (matroidTuttePolynomial_coeff_pos_of_mem_support M d hd) ?_⟩
    apply Finset.prod_pos
    intro b hb
    exact pow_pos (hv b) _

end

end DaisyRips
