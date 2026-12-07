/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundFixedGirth

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- An isomorphism of actual grounds preserves the number of loops,
including for infinite ambient types. -/
theorem MatroidGroundIso.loops_ncard_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (i : MatroidGroundIso M N) : M.loops.ncard = N.loops.ncard := by
  let m : {x : M.E // x.val ∈ M.loops} ≃ M.loops :=
    Equiv.subtypeSubtypeEquivSubtype (fun {_} h => M.loops_subset_ground h)
  let n : {x : N.E // x.val ∈ N.loops} ≃ N.loops :=
    Equiv.subtypeSubtypeEquivSubtype (fun {_} h => N.loops_subset_ground h)
  have he (x : M.E) : x.val ∈ M.loops ↔ (i.toEquiv x).val ∈ N.loops := by
    have h := i.nonloop_iff x
    rw [← Matroid.not_isLoop_iff x.prop, ← Matroid.not_isLoop_iff (i.toEquiv x).prop] at h
    exact not_iff_not.mp h
  let e : M.loops ≃ N.loops := m.symm.trans ((i.toEquiv.subtypeEquiv he).trans n)
  exact Nat.card_congr e

/-- The uniform/free candidate has exactly the coloops in its free summand. -/
theorem matroidFixedGirthCandidate_coloop_count (c p d : ℕ) (hc : 0 < c) :
    (matroidFixedGirthCandidate c p d).coloops.toFinset.card = d := by
  let K := matroidFixedGirthCandidate c p d
  have he (x : Fin d) : K.IsColoop (Sum.inr x) := by
    apply Matroid.isColoop_iff_forall_mem_isBase.mpr
    intro B hB
    have h := (Matroid.sum_isBase_iff.mp hB).2
    change x ∈ Sum.inr ⁻¹' B
    rw [Matroid.freeOn_isBase_iff.mp h]
    exact Set.mem_univ x
  have hd : d ≤ K.coloops.toFinset.card := by
    have hsub : Sum.inr '' (univ : Set (Fin d)) ⊆ K.coloops := by
      rintro _ ⟨x, _, rfl⟩
      exact he x
    have h := Set.ncard_le_ncard hsub
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_eq_toFinset_card' K.coloops] at h
    simpa using h
  have hr : K✶.eRank.toNat = c - 1 + 1 := by
    change (matroidFixedGirthCandidate c p d)✶.eRank.toNat = _
    rw [matroidFixedGirthCandidate_dual_rank, ENat.toNat_natCast]
    omega
  obtain ⟨hcap, hcard⟩ := matroidDualCap_data K (c-1) (p+1) hr
    (matroidFixedGirthCandidate_girth c p d hc)
  rw [Matroid.dual_loops, matroidFixedGirthCandidate_ground_card] at hcard
  change K.coloops.toFinset.card = d
  omega

/-- Basis-count saturation and the least dual cap both characterize the
uniform/free isomorphism type at any positive finite girth. These
characterizations hold even at ranks where the sphere count is zero. -/
theorem matroidFixedGirth_basis_and_cap_eq_iff {α : Type*} [Fintype α]
    (M : Matroid α) (g : ℕ) (hG : matroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    let K := matroidFixedGirthCandidate c p d
    (matroidIndependentLayerCount M M.eRank.toNat = (c+p).choose p ↔
      Nonempty (MatroidGroundIso M K)) ∧
    (matroidHyperplaneCap M✶ = c-1 ↔ Nonempty (MatroidGroundIso M K)) := by
  let c := M✶.eRank.toNat
  let p := g - 1
  let d := M.eRank.toNat - p
  let K := matroidFixedGirthCandidate c p d
  have hG' : finiteMatroidGirth M = (g : ℕ∞) :=
    (finiteMatroidGirth_eq_matroidGirth M).trans hG
  obtain ⟨hc, hg, hgr⟩ := finiteMatroidFiniteGirth_parameters M g hG'
  have hpg : p+1 = g := by dsimp [p]; omega
  have hrd : M.eRank.toNat = p + d := by dsimp [p, d]; omega
  have hn : M.E.toFinset.card = c + p + d := by
    have he := matroidRank_add_dual_rank M
    change M.eRank.toNat + c = _ at he
    omega
  have hcap := (matroidDualCap_data M (c-1) g (by change c = _; omega) hG).2
  rw [Matroid.dual_loops] at hcap
  have hsmall : matroidSmallSetsIndependent M p := by
    intro I hI hIp
    refine matroidIndep_of_card_lt_circuits M (g := g) ?_ I hI (by omega)
    intro C hC
    have h := matroidGirth_le_circuit_card M C ((mem_matroidCircuitFinsets M C).mp hC)
    rw [hG] at h
    have hh : g ≤ C.card := by exact_mod_cast h
    omega
  have hIso_of_coloops (hd : d ≤ M.coloops.toFinset.card) :
      Nonempty (MatroidGroundIso M K) :=
    matroidFixedGirthCandidate_groundIso_of_coloop_lower M c p d hc hn rfl
      (hpg.symm ▸ hG) hd
  change (_ ↔ Nonempty (MatroidGroundIso M K)) ∧ (_ ↔ Nonempty (MatroidGroundIso M K))
  constructor
  · constructor
    · intro hb
      exact hIso_of_coloops (matroidGirthMinimumBasis_coloops M c p d hn hrd hsmall (hrd ▸ hb))
    · rintro ⟨i⟩
      rw [i.independentLayerCount_eq, hrd, matroidFixedGirthCandidate_layerCount,
        matroidGirthLayerPolynomial_coeff_rank]
  · constructor
    · intro h
      exact hIso_of_coloops (by omega)
    · rintro ⟨i⟩
      have hl := i.dual.loops_ncard_eq
      rw [Matroid.dual_loops, Matroid.dual_loops, Set.ncard_eq_toFinset_card',
        Set.ncard_eq_toFinset_card', matroidFixedGirthCandidate_coloop_count c p d hc] at hl
      omega

/-- The sphere-count comparison is strict precisely above the least
dual cap and in ranks with a positive basis-layer weight. -/
theorem matroidSphereCount_fixedGirth_strict_iff_cap {α : Type} [Fintype α]
    (M : Matroid α) (g : ℕ) (hG : matroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    finiteMatroidSphereCount (matroidFixedGirthCandidate c p d) < finiteMatroidSphereCount M ↔
      3 ≤ M.eRank.toNat ∧ c-1 < matroidHyperplaneCap M✶ := by
  let c := M✶.eRank.toNat
  let K := matroidFixedGirthCandidate c (g-1) (M.eRank.toNat-(g-1))
  have hG' := (finiteMatroidGirth_eq_matroidGirth M).trans hG
  obtain ⟨hc, hg, _⟩ := finiteMatroidFiniteGirth_parameters M g hG'
  have hcap := (matroidDualCap_data M (c-1) g (by change c = _; omega) hG).1
  have he := (matroidFixedGirth_basis_and_cap_eq_iff M g hG).2
  have h := finiteMatroidSphereCount_fixedGirth_minimum M g hg hG'
  change finiteMatroidSphereCount K < finiteMatroidSphereCount M ↔ _
  have hEq : finiteMatroidSphereCount M = finiteMatroidSphereCount K ↔
      M.eRank.toNat < 3 ∨ matroidHyperplaneCap M✶ = c-1 :=
    h.2.trans (or_congr_right he.symm)
  constructor
  · intro hlt
    have hh := fun hab => hlt.ne ((hEq.mpr hab).symm)
    omega
  · rintro ⟨hr, hA⟩
    have hne : finiteMatroidSphereCount K ≠ finiteMatroidSphereCount M := by
      intro heq
      have hh := hEq.mp heq.symm
      omega
    exact lt_of_le_of_ne h.1 hne

/-- The nonloop hyperplane cap enumerated on the actual finite ground. -/
def finiteMatroidHyperplaneCap {α : Type*} (N : Matroid α) [N.Finite] : ℕ :=
  letI : Fintype N.E := N.ground_finite.fintype
  matroidHyperplaneCap (N.restrictSubtype N.E)

private theorem finiteMatroidHyperplaneCap_dual_eq_restriction {α : Type*}
    (M : Matroid α) [M.Finite] :
    letI : Fintype M.E := M.ground_finite.fintype
    finiteMatroidHyperplaneCap M✶ = matroidHyperplaneCap (M.restrictSubtype M.E)✶ := by
  rw [Matroid.restrictSubtype_dual]
  rfl

/-- The basis-count and dual-cap characterizations apply to finite grounds
in arbitrary ambient types. -/
theorem finiteMatroidFixedGirth_basis_and_cap_eq_iff {α : Type*} (M : Matroid α) [M.Finite]
    (g : ℕ) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    let K := matroidFixedGirthCandidate c p d
    (finiteMatroidIndependentLayerCount M M.eRank.toNat = (c+p).choose p ↔
      Nonempty (MatroidGroundIso M K)) ∧
    (finiteMatroidHyperplaneCap M✶ = c-1 ↔ Nonempty (MatroidGroundIso M K)) := by
  let : Fintype M.E := M.ground_finite.fintype
  let R := M.restrictSubtype M.E
  let K := matroidFixedGirthCandidate M✶.eRank.toNat (g-1) (M.eRank.toNat-(g-1))
  have h := matroidFixedGirth_basis_and_cap_eq_iff R g hG
  dsimp only at h
  rw [matroidGroundRestriction_dual_eRank, matroidGroundRestriction_eRank,
    ← finiteMatroidHyperplaneCap_dual_eq_restriction M] at h
  have he : Nonempty (MatroidGroundIso R K) ↔ Nonempty (MatroidGroundIso M K) := by
    constructor
    · rintro ⟨i⟩
      exact ⟨(matroidGroundRestrictionIso M).trans i⟩
    · rintro ⟨i⟩
      exact ⟨(matroidGroundRestrictionIso M).symm.trans i⟩
  exact ⟨h.1.trans he, h.2.trans he⟩

/-- The strict cap comparison only requires finiteness of the actual ground. -/
theorem finiteMatroidSphereCount_fixedGirth_strict_iff_cap {α : Type}
    (M : Matroid α) [M.Finite] (g : ℕ) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    finiteMatroidSphereCount (matroidFixedGirthCandidate c p d) < finiteMatroidSphereCount M ↔
      3 ≤ M.eRank.toNat ∧ c-1 < finiteMatroidHyperplaneCap M✶ := by
  let : Fintype M.E := M.ground_finite.fintype
  let R := M.restrictSubtype M.E
  have h := matroidSphereCount_fixedGirth_strict_iff_cap R g hG
  dsimp only at h
  rw [matroidGroundRestriction_dual_eRank, matroidGroundRestriction_eRank,
    ← finiteMatroidHyperplaneCap_dual_eq_restriction M,
    ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq] at h
  exact h

/-- The same strict cap criterion holds for integral third homology. -/
theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedGirth_strict_iff_cap
    {α : Type} [DecidableEq α] (M : Matroid α) [M.Finite]
    (g : ℕ) (hG : finiteMatroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g - 1
    let d := M.eRank.toNat - p
    let K := matroidFixedGirthCandidate c p d
    Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily K)))) <
      Module.finrank ℤ (integralSingularHomology 3
        (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) ↔
      3 ≤ M.eRank.toNat ∧ c-1 < finiteMatroidHyperplaneCap M✶ := by
  dsimp only
  rw [finiteMatroidScaleTwoRipsIntegralH3_finrank, finiteMatroidScaleTwoRipsIntegralH3_finrank]
  exact finiteMatroidSphereCount_fixedGirth_strict_iff_cap M g hG

/-- The circuit charge has a constant zero part through size three and is
strictly increasing thereafter. -/
theorem matroidCircuitInsertionCharge_eq_iff {g s : ℕ} (hgs : g ≤ s) :
    matroidCircuitInsertionCharge s = matroidCircuitInsertionCharge g ↔ s ≤ max g 3 := by
  by_cases hg : 4 ≤ g
  · rw [max_eq_left (by omega : 3 ≤ g)]
    constructor
    · intro he
      by_contra hn
      have hlt : g < s := by omega
      exact (matroidCircuitInsertionCharge_strictMonoOn hg (hg.trans hgs) hlt).ne' he
    · intro hs
      rw [le_antisymm hs hgs]
  · have hg' : g ≤ 3 := by omega
    rw [max_eq_right hg', matroidCircuitInsertionCharge_eq_zero hg']
    constructor
    · intro he
      by_contra hn
      have h4 : 4 ≤ s := by omega
      have hq : (0 : ℚ) < matroidCircuitInsertionCharge 4 := by
        norm_num [matroidCircuitInsertionCharge, Nat.choose_succ_succ]
      exact (hq.trans_le (matroidCircuitInsertionCharge_monotone h4)).ne' he
    · exact matroidCircuitInsertionCharge_eq_zero

/-- Charging every dependent extension at the circuit-size lower bound
is exact precisely when all circuits lie in the same charge level. -/
theorem matroidSphereCount_girthWeightedLayers_eq_iff {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) {g : ℕ}
    (hG : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card) :
    (∑ k ∈ Finset.range (M.E.toFinset.card + 1),
      (matroidIndependentLayerCount M k : ℚ) * matroidGirthLayerWeight M.E.toFinset.card g k) =
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ↔
      ∀ C ∈ matroidCircuitFinsets M, C.card ≤ max g 3 := by
  let f (C : Finset α) := (matroidCircuitInsertionCharge C.card - matroidCircuitInsertionCharge g) *
    ((C.card : ℚ) * matroidCircuitContractionCount M C)
  have hf (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) :
      0 < (C.card : ℚ) * matroidCircuitContractionCount M C := by
    have hpos : 0 < matroidCircuitContractionCount M C := by
      unfold matroidCircuitContractionCount matroidIndependentSetCount
      exact Finset.card_pos.mpr ⟨∅, Set.mem_toFinset.mpr (by simp [matroidIndependenceFamily])⟩
    have hc : (0 : ℚ) < C.card := by
      have hne := ((mem_matroidCircuitFinsets M C).mp hC).nonempty
      have hp : 0 < C.card := Finset.card_pos.mpr (by simpa using hne)
      exact_mod_cast hp
    exact mul_pos hc (by exact_mod_cast hpos)
  have hn (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) : 0 ≤ f C :=
    mul_nonneg (sub_nonneg.mpr (matroidCircuitInsertionCharge_monotone (hG C hC))) (hf C hC).le
  have hexact := matroidSphereCount_eq_girthWeightedLayers M g
  let L := ∑ k ∈ Finset.range (M.E.toFinset.card + 1),
    (matroidIndependentLayerCount M k : ℚ) * matroidGirthLayerWeight M.E.toFinset.card g k
  change (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) = L + ∑ C ∈ matroidCircuitFinsets M, f C
    at hexact
  change (L = (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)) ↔ _
  have heq : (L = (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)) ↔
      (∑ C ∈ matroidCircuitFinsets M, f C) = 0 := by
    constructor <;> intro h <;> linarith only [h, hexact]
  rw [heq, Finset.sum_eq_zero_iff_of_nonneg hn]
  apply forall₂_congr
  intro C hC
  change f C = 0 ↔ _
  rw [mul_eq_zero, or_iff_left (hf C hC).ne', sub_eq_zero]
  exact matroidCircuitInsertionCharge_eq_iff (hG C hC)

/-- At girth at least four the girth-rate lower bound is saturated exactly
when every circuit has girth size. -/
theorem matroidSphereCount_girthWeightedLayers_eq_iff_allCircuits_eq {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) {g : ℕ} (hg : 4 ≤ g)
    (hG : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card) :
    (∑ k ∈ Finset.range (M.E.toFinset.card + 1),
      (matroidIndependentLayerCount M k : ℚ) * matroidGirthLayerWeight M.E.toFinset.card g k) =
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ↔
      ∀ C ∈ matroidCircuitFinsets M, C.card = g := by
  rw [matroidSphereCount_girthWeightedLayers_eq_iff M hG, max_eq_left (by omega : 3 ≤ g)]
  exact forall₂_congr fun C hC => ⟨fun h => le_antisymm h (hG C hC), fun h => h.le⟩

end
end DaisyRips
