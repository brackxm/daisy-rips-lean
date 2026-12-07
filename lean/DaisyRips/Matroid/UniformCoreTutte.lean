/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.TutteClassCoefficients

open Set Finset
open scoped Classical Matroid

namespace DaisyRips

/-- Independence in the class of uniform matroids with additional loops and
coloops. The core is what remains after discarding the actual loops and
coloops, which removes any ambiguity at the uniform ranks zero and full. -/
def HasUniformCore {α : Type*} (M : Matroid α) : Prop :=
  ∀ I : Set α, M.Indep I ↔ I ⊆ M.E \ M.loops ∧
    (I \ M.coloops).ncard ≤ M.eRank.toNat - M.coloops.ncard

private noncomputable def matroidGroundTag {α : Type*} (M : Matroid α) (a : M.E) : Fin 3 :=
  if a.1 ∈ M.loops then 0 else if a.1 ∈ M.coloops then 1 else 2

private theorem matroidGroundTag_zero {α : Type*} (M : Matroid α) (a : M.E) :
    matroidGroundTag M a = 0 ↔ a.1 ∈ M.loops := by
  by_cases hl : a.1 ∈ M.loops <;> by_cases hc : a.1 ∈ M.coloops <;>
    simp [matroidGroundTag, hl, hc]

private theorem matroidGroundTag_one {α : Type*} (M : Matroid α) (a : M.E) :
    matroidGroundTag M a = 1 ↔ a.1 ∈ M.coloops := by
  by_cases hl : a.1 ∈ M.loops
  · have hc : a.1 ∉ M.coloops := (show M.IsLoop a.1 from hl).not_isColoop
    simp [matroidGroundTag, hl, hc]
  · by_cases hc : a.1 ∈ M.coloops <;> simp [matroidGroundTag, hl, hc]

private theorem ground_preimage_ncard {α : Type*} (M : Matroid α) (S : Set α) (hS : S ⊆ M.E) :
    (Subtype.val ⁻¹' S : Set M.E).ncard = S.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, Set.image_preimage_eq_iff.mpr]
  simpa using hS

private theorem matroidGroundTag_two {γ : Type*} (P : Matroid γ) : {a | matroidGroundTag P a = 2} =
    (Subtype.val ⁻¹' (P.loops ∪ P.coloops))ᶜ := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_union]
  by_cases hL : a.1 ∈ P.loops <;> by_cases hC : a.1 ∈ P.coloops <;>
    simp [matroidGroundTag, hL, hC]

private theorem matroidLoops_disjoint_coloops {γ : Type*} (P : Matroid γ) : Disjoint P.loops P.coloops :=
  Set.disjoint_left.mpr fun _ hl hc => (show P.IsLoop _ from hl).not_isColoop hc

private theorem matroidGroundTag_fiber_ncard_of_cards_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hcard : M.E.toFinset.card = N.E.toFinset.card)
    (hl : M.loops.toFinset.card = N.loops.toFinset.card)
    (hc : M.coloops.toFinset.card = N.coloops.toFinset.card) (i : Fin 3) :
    {a | matroidGroundTag M a = i}.ncard = {a | matroidGroundTag N a = i}.ncard := by
  have h0 (P : Matroid α) : {a | matroidGroundTag P a = 0} = Subtype.val ⁻¹' P.loops := by
    ext a
    exact matroidGroundTag_zero P a
  have h1 (P : Matroid α) : {a | matroidGroundTag P a = 1} = Subtype.val ⁻¹' P.coloops := by
    ext a
    exact matroidGroundTag_one P a
  have h0N : {a | matroidGroundTag N a = 0} = Subtype.val ⁻¹' N.loops := by
    ext a
    exact matroidGroundTag_zero N a
  have h1N : {a | matroidGroundTag N a = 1} = Subtype.val ⁻¹' N.coloops := by
    ext a
    exact matroidGroundTag_one N a
  fin_cases i
  · change {a | matroidGroundTag M a = 0}.ncard = {a | matroidGroundTag N a = 0}.ncard
    rw [h0, h0N, ground_preimage_ncard _ _ M.loops_subset_ground,
      ground_preimage_ncard _ _ N.loops_subset_ground]
    simpa only [Set.ncard_eq_toFinset_card'] using hl
  · change {a | matroidGroundTag M a = 1}.ncard = {a | matroidGroundTag N a = 1}.ncard
    rw [h1, h1N, ground_preimage_ncard _ _ M.coloops_subset_ground,
      ground_preimage_ncard _ _ N.coloops_subset_ground]
    simpa only [Set.ncard_eq_toFinset_card'] using hc
  · change {a | matroidGroundTag M a = 2}.ncard = {a | matroidGroundTag N a = 2}.ncard
    rw [matroidGroundTag_two, matroidGroundTag_two, Set.ncard_compl, Set.ncard_compl]
    rw [ground_preimage_ncard _ _ (Set.union_subset M.loops_subset_ground M.coloops_subset_ground),
      ground_preimage_ncard _ _ (Set.union_subset N.loops_subset_ground N.coloops_subset_ground),
      Set.ncard_union_eq (matroidLoops_disjoint_coloops M), Set.ncard_union_eq (matroidLoops_disjoint_coloops N)]
    simp only [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', hcard, hl, hc]

/-- The rank, size, and loop and coloop counts identify a uniform-core matroid. -/
noncomputable def matroidUniformCore_groundIso_of_cards_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (hM : HasUniformCore M) (hN : HasUniformCore N)
    (hcard : M.E.toFinset.card = N.E.toFinset.card) (hr : M.eRank.toNat = N.eRank.toNat)
    (hlc : M.loops.toFinset.card = N.loops.toFinset.card)
    (hcc : M.coloops.toFinset.card = N.coloops.toFinset.card) : MatroidGroundIso M N := by
  let E (i : Fin 3) : {a // matroidGroundTag M a = i} ≃ {a // matroidGroundTag N a = i} :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact matroidGroundTag_fiber_ncard_of_cards_eq M N hcard hlc hcc i)
  let e : M.E ≃ N.E := Equiv.ofFiberEquiv E
  have htag (x : M.E) : matroidGroundTag N (e x) = matroidGroundTag M x :=
    Equiv.ofFiberEquiv_map E x
  have eL (x : M.E) : (e x).1 ∈ N.loops ↔ x.1 ∈ M.loops := by
    rw [← matroidGroundTag_zero, ← matroidGroundTag_zero, htag]
  have eC (x : M.E) : (e x).1 ∈ N.coloops ↔ x.1 ∈ M.coloops := by
    rw [← matroidGroundTag_one, ← matroidGroundTag_one, htag]
  refine MatroidGroundIso.ofIndepEquiv M N e fun I => ?_
  rw [Matroid.restrictSubtype_indep_iff, Matroid.restrictSubtype_indep_iff, hM, hN]
  have hl : Subtype.val '' I ⊆ M.E \ M.loops ↔
      Subtype.val '' (e '' I) ⊆ N.E \ N.loops := by
    constructor
    · intro h y hy
      obtain ⟨v, ⟨u, hu, rfl⟩, rfl⟩ := hy
      exact ⟨(e u).prop, fun hloop => (h ⟨u, hu, rfl⟩).2 ((eL u).1 hloop)⟩
    · intro h x hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u.prop, fun hloop => (h ⟨e u, ⟨u, hu, rfl⟩, rfl⟩).2 ((eL u).2 hloop)⟩
  have himage : (e '' I) \ (Subtype.val ⁻¹' N.coloops) =
      e '' (I \ (Subtype.val ⁻¹' M.coloops)) := by
    rw [← Set.image_sdiff_preimage]
    congr 2
    ext x
    exact eC x
  have hc : M.coloops.ncard = N.coloops.ncard := by
    simpa only [Set.ncard_eq_toFinset_card'] using hcc
  rw [hl, ← Set.image_sdiff_preimage, ← Set.image_sdiff_preimage, himage, Set.ncard_image_of_injective _ Subtype.coe_injective,
    Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_image_of_injective _ e.injective, hr, hc]

/-- The ordinary Tutte polynomial identifies a uniform-core matroid up to
isomorphism on its actual ground, including when its ambient type is larger. -/
noncomputable def matroidUniformCore_groundIso_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (hM : HasUniformCore M) (hN : HasUniformCore N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) : MatroidGroundIso M N :=
  matroidUniformCore_groundIso_of_cards_eq M N hM hN
    (matroidGroundCard_eq_of_tutte_eq M N hT) (matroidRank_eq_of_tutte_eq M N hT)
    (matroid_loop_coloop_cards_eq_of_tutte_eq M N hT).1
    (matroid_loop_coloop_cards_eq_of_tutte_eq M N hT).2

/-- Ordinary Tutte sufficiency for uniform matroids with additional loops and coloops. -/
theorem matroidUniformCore_invariants_eq_of_tutte_eq {α β : Type} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (hM : HasUniformCore M) (hN : HasUniformCore N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  have he := (matroidUniformCore_groundIso_of_tutte_eq M N hM hN hT).finiteMatroidGInvariant_eq
  exact finiteMatroidInvariants_eq_of_GInvariant_eq M N he

end DaisyRips
