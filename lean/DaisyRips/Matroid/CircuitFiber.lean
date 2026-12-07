/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Data.Fintype.Sets

open Set
open scoped Matroid

namespace DaisyRips

/-- The actual independent-set fiber of the actual fundamental circuit. -/
abbrev MatroidFundCircuitFiber {α : Type*} (M : Matroid α) (C : Set α) (j : α) :=
  {S : Set α // M.Indep S ∧ j ∉ S ∧ M.fundCircuit j S = C}

/-- Independent sets of the actual contraction by the actual circuit closure. -/
abbrev MatroidClosureContractionIndep {α : Type*} (M : Matroid α) (C : Set α) :=
  {R : Set α // (M ／ M.closure C).Indep R}

section Sets

variable {α : Type*} {M : Matroid α} {C S R : Set α} {j : α}

theorem matroidCircuit_sdiff_singleton_isBasis_closure (hC : M.IsCircuit C) (hj : j ∈ C) :
    M.IsBasis (C \ {j}) (M.closure C) :=
  (hC.sdiff_singleton_isBasis hj).isBasis_closure_right

theorem matroidCircuitFiber_subset (hfund : M.fundCircuit j S = C) : C \ {j} ⊆ S := by
  have hCI : C ⊆ insert j S := by
    simpa only [hfund] using M.fundCircuit_subset_insert j S
  intro x hx
  rcases hCI hx.1 with hxj | hxS
  · exact False.elim (hx.2 (by simpa only [mem_singleton_iff] using hxj))
  · exact hxS

/-- Independence rules out any extra point in the closure of the circuit. -/
theorem matroidCircuitFiber_closure_inter (hC : M.IsCircuit C) (hS : M.Indep S)
    (hfund : M.fundCircuit j S = C) : M.closure C ∩ S = C \ {j} := by
  have h := hS.closure_inter_eq_self_of_subset (matroidCircuitFiber_subset hfund)
  simpa only [hC.closure_sdiff_singleton_eq j] using h

/-- The outside-closure part is canonical, rather than an assumed decomposition. -/
theorem matroidCircuitFiber_decomposition (hC : M.IsCircuit C) (hS : M.Indep S)
    (hfund : M.fundCircuit j S = C) : S = (C \ {j}) ∪ (S \ M.closure C) := by
  classical
  have hCS := matroidCircuitFiber_subset hfund
  have hinter := matroidCircuitFiber_closure_inter hC hS hfund
  ext x
  constructor
  · intro hxS
    by_cases hxcl : x ∈ M.closure C
    · exact Or.inl (hinter ▸ (show x ∈ M.closure C ∩ S from ⟨hxcl,hxS⟩))
    · exact Or.inr ⟨hxS,hxcl⟩
  · rintro (hx | hx)
    · exact hCS hx
    · exact hx.1

/-- The actual matroid contraction criterion proves the remainder independent. -/
theorem matroidCircuitFiber_remainder_indep (hC : M.IsCircuit C) (hj : j ∈ C)
    (hS : M.Indep S) (hfund : M.fundCircuit j S = C) :
    (M ／ M.closure C).Indep (S \ M.closure C) := by
  apply (matroidCircuit_sdiff_singleton_isBasis_closure hC hj).contract_indep_iff.mpr
  constructor
  · rw [union_comm, ← matroidCircuitFiber_decomposition hC hS hfund]
    exact hS
  · exact disjoint_sdiff_right

/-- Conversely, an actual contraction-independent remainder gives an actual
fundamental-circuit fiber element; no additional disjointness premise is needed. -/
theorem matroidCircuit_union_contractionIndep (hC : M.IsCircuit C) (hj : j ∈ C)
    (hR : (M ／ M.closure C).Indep R) :
    M.Indep ((C \ {j}) ∪ R) ∧ j ∉ (C \ {j}) ∪ R ∧
      M.fundCircuit j ((C \ {j}) ∪ R) = C := by
  have hpair := (matroidCircuit_sdiff_singleton_isBasis_closure hC hj).contract_indep_iff.mp hR
  have hi : M.Indep ((C \ {j}) ∪ R) := by
    simpa only [union_comm] using hpair.1
  have hjcl : j ∈ M.closure C := M.subset_closure C hC.subset_ground hj
  refine ⟨hi, ?_, ?_⟩
  · rintro (hjbase | hjR)
    · exact hjbase.2 (mem_singleton j)
    · exact Set.disjoint_left.mp hpair.2 hjcl hjR
  · apply (hC.eq_fundCircuit_of_subset hi ?_).symm
    intro x hx
    by_cases hxj : x = j
    · exact Or.inl hxj
    · exact Or.inr (Or.inl ⟨hx,by simpa only [mem_singleton_iff] using hxj⟩)

theorem matroidCircuit_contractionRemainder_union (hC : M.IsCircuit C) (hj : j ∈ C)
    (hR : (M ／ M.closure C).Indep R) :
    ((C \ {j}) ∪ R) \ M.closure C = R := by
  have hb := matroidCircuit_sdiff_singleton_isBasis_closure hC hj
  have hd := (hb.contract_indep_iff.mp hR).2
  ext x
  constructor
  · rintro ⟨hx,hxcl⟩
    rcases hx with hxbase | hxR
    · exact False.elim (hxcl (hb.subset hxbase))
    · exact hxR
  · intro hx
    exact ⟨Or.inr hx, fun hxcl => Set.disjoint_left.mp hd hxcl hx⟩

theorem matroidCircuitFiber_iff_exists (hC : M.IsCircuit C) (hj : j ∈ C) :
    (M.Indep S ∧ j ∉ S ∧ M.fundCircuit j S = C) ↔
      ∃ R, (M ／ M.closure C).Indep R ∧ S = (C \ {j}) ∪ R := by
  constructor
  · intro h
    exact ⟨S \ M.closure C, matroidCircuitFiber_remainder_indep hC hj h.1 h.2.2,
      matroidCircuitFiber_decomposition hC h.1 h.2.2⟩
  · rintro ⟨R,hR,rfl⟩
    exact matroidCircuit_union_contractionIndep hC hj hR

/-- The actual fiber/contraction equivalence, valid for arbitrary matroid ground
sets and including one-element loop circuits. No finiteness assumption is used. -/
noncomputable def matroidCircuitFiberEquiv (M : Matroid α) (C : Set α) (j : α)
    (hC : M.IsCircuit C) (hj : j ∈ C) :
    MatroidFundCircuitFiber M C j ≃ MatroidClosureContractionIndep M C where
  toFun S := ⟨S.1 \ M.closure C,
    matroidCircuitFiber_remainder_indep hC hj S.2.1 S.2.2.2⟩
  invFun R := ⟨(C \ {j}) ∪ R.1,matroidCircuit_union_contractionIndep hC hj R.2⟩
  left_inv S := Subtype.ext (matroidCircuitFiber_decomposition hC S.2.1 S.2.2.2).symm
  right_inv R := Subtype.ext (matroidCircuit_contractionRemainder_union hC hj R.2)

@[simp] theorem matroidCircuitFiberEquiv_apply (M : Matroid α) (C : Set α) (j : α)
    (hC : M.IsCircuit C) (hj : j ∈ C) (S : MatroidFundCircuitFiber M C j) :
    (matroidCircuitFiberEquiv M C j hC hj S).1 = S.1 \ M.closure C := rfl

@[simp] theorem matroidCircuitFiberEquiv_symm_apply (M : Matroid α) (C : Set α) (j : α)
    (hC : M.IsCircuit C) (hj : j ∈ C) (R : MatroidClosureContractionIndep M C) :
    ((matroidCircuitFiberEquiv M C j hC hj).symm R).1 = (C \ {j}) ∪ R.1 := rfl

end Sets

/-- The finite wrapper is only the canonical finset/set coercion equivalence
(whose inverse is Set.toFinset), composed with the proved actual matroid fiber
equivalence. Its ground set is still arbitrary, rather than assumed universal. -/
noncomputable def matroidCircuitFiberFinsetEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (C : Finset α) (j : α)
    (hC : M.IsCircuit (C : Set α)) (hj : j ∈ C) :
    {S : Finset α // M.Indep (S : Set α) ∧ j ∉ S ∧
      M.fundCircuit j (S : Set α) = (C : Set α)} ≃
    {R : Finset α // (M ／ M.closure (C : Set α)).Indep (R : Set α)} := by
  classical
  let eS : {S : Finset α // M.Indep (S : Set α) ∧ j ∉ S ∧
      M.fundCircuit j (S : Set α) = (C : Set α)} ≃
      MatroidFundCircuitFiber M (C : Set α) j :=
    Fintype.finsetEquivSet.subtypeEquiv (fun _ => Iff.rfl)
  let eR : {R : Finset α // (M ／ M.closure (C : Set α)).Indep (R : Set α)} ≃
      MatroidClosureContractionIndep M (C : Set α) :=
    Fintype.finsetEquivSet.subtypeEquiv (fun _ => Iff.rfl)
  exact eS.trans ((matroidCircuitFiberEquiv M (C : Set α) j hC hj).trans eR.symm)

end DaisyRips
