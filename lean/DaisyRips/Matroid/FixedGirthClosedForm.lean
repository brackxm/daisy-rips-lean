/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FixedGirthMinimum
import DaisyRips.Matroid.NullityOne

open Finset Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def shiftedLayerPolynomial (c p d : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range (p+1), C ((c+j-1).choose j) * X^j * (1+X)^(p+d-j)

private theorem shiftedLayerPolynomial_zero_corank (p d : ℕ) :
    shiftedLayerPolynomial 0 p d = (1+X)^(p+d) := by
  unfold shiftedLayerPolynomial
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega : j-1 < j), C_0, zero_mul, zero_mul]
  · simp

private theorem shiftedLayerPolynomial_pascal (c p d : ℕ) :
    shiftedLayerPolynomial (c+1) (p+1) d =
      shiftedLayerPolynomial c (p+1) d + X * shiftedLayerPolynomial (c+1) p d := by
  let term (a b j : ℕ) : Polynomial ℕ :=
    C ((a+j-1).choose j) * X^j * (1+X)^(b+d-j)
  change ∑ j ∈ Finset.range (p+1+1), term (c+1) (p+1) j =
    (∑ j ∈ Finset.range (p+1+1), term c (p+1) j) + X * ∑ j ∈ Finset.range (p+1), term (c+1) p j
  rw [Finset.sum_range_succ' (term (c+1) (p+1)), Finset.sum_range_succ' (term c (p+1)), Finset.mul_sum]
  have hzero (a : ℕ) : term a (p+1) 0 = (1+X)^(p+1+d) := by simp [term]
  rw [hzero, hzero, add_right_comm _ ((1+X : Polynomial ℕ)^(p+1+d)) _, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [term]
  rw [show c+1+(j+1)-1 = (c+j)+1 by omega, Nat.choose_succ_succ,
    show c+(j+1)-1 = c+j by omega, show c+1+j-1 = c+j by omega,
    show p+1+d-(j+1) = p+d-j by omega, Polynomial.C_add]
  simp only [pow_succ]
  ring

/-- The uniform/free layer polynomial in the shifted binomial basis of the
fixed-girth layer bound. The parameters are corank, uniform rank, and the
size of the free summand. -/
theorem matroidGirthLayerPolynomial_eq_shifted_binomial_sum (c p d : ℕ) :
    matroidGirthLayerPolynomial c p d =
      ∑ j ∈ Finset.range (p+1), C ((c+j-1).choose j) * X^j * (1+X)^(p+d-j) := by
  change matroidGirthLayerPolynomial c p d = shiftedLayerPolynomial c p d
  induction h : c+p using Nat.strong_induction_on generalizing c p with
  | ind m ih =>
    cases c with
    | zero => rw [matroidGirthLayerPolynomial_zero_corank, shiftedLayerPolynomial_zero_corank]
    | succ c =>
      cases p with
      | zero => simp [matroidGirthLayerPolynomial_zero_uniformRank, shiftedLayerPolynomial]
      | succ p =>
        rw [matroidGirthLayerPolynomial_pascal, shiftedLayerPolynomial_pascal,
          ih (c+(p+1)) (by omega) c (p+1) rfl, ih (c+1+p) (by omega) (c+1) p rfl]

/-- The binomial layer sum, with out-of-range shifted indices contributing zero. -/
def matroidGirthBinomialLayer (c p d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (p+1), (c+j-1).choose j * (if j ≤ k then (p+d-j).choose (k-j) else 0)

/-- The candidate coefficient is the explicit fixed-girth binomial layer. -/
theorem matroidGirthLayerPolynomial_coeff_eq_binomialLayer (c p d k : ℕ) :
    (matroidGirthLayerPolynomial c p d).coeff k = matroidGirthBinomialLayer c p d k := by
  rw [matroidGirthLayerPolynomial_eq_shifted_binomial_sum, Polynomial.finsetSum_coeff,
    matroidGirthBinomialLayer]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_one_add_X_pow]

/-- At finite girth a circuit of that cardinality attains the defining infimum. -/
theorem matroidExists_circuit_card_of_girth {α : Type*} [Fintype α] (M : Matroid α) (g : ℕ)
    (hG : matroidGirth M = (g : ℕ∞)) : ∃ C ∈ matroidCircuitFinsets M, C.card = g := by
  have hn : (matroidCircuitFinsets M).Nonempty := by
    by_contra! h
    simp [matroidGirth, h] at hG
  obtain ⟨C, hC, hc⟩ := Finset.exists_mem_eq_inf (matroidCircuitFinsets M) hn (fun C => (C.card : ℕ∞))
  change matroidGirth M = (C.card : ℕ∞) at hc
  exact ⟨C, hC, by exact_mod_cast hc.symm.trans hG⟩

private theorem smallSetsIndependent_of_girth {α : Type*} [Fintype α] (M : Matroid α) (p : ℕ)
    (hG : matroidGirth M = ((p+1 : ℕ) : ℕ∞)) : matroidSmallSetsIndependent M p := by
  intro I hI hi
  apply matroidIndep_of_card_lt_circuits M (g := p+1) _ I hI (by omega)
  intro C hC
  have hh := matroidGirth_le_circuit_card M C ((mem_matroidCircuitFinsets M C).mp hC)
  rw [hG] at hh
  exact_mod_cast hh

/-- The binomial sum bounds each independent-set layer at the specified finite girth. -/
theorem matroidGirthBinomialLayer_le {α : Type*} [Fintype α] (M : Matroid α) (c p d k : ℕ)
    (hn : M.E.toFinset.card = c+p+d) (hr : M.eRank.toNat = p+d)
    (hG : matroidGirth M = ((p+1 : ℕ) : ℕ∞)) :
    matroidGirthBinomialLayer c p d k ≤ matroidIndependentLayerCount M k := by
  rw [← matroidGirthLayerPolynomial_coeff_eq_binomialLayer]
  exact matroidGirthLayerPolynomial_coeff_le M c p d hn hr (smallSetsIndependent_of_girth M p hG) k

/-- Simultaneous equality in the binomial layer bound is equivalent to
being isomorphic on the ground to the uniform/free candidate. -/
theorem matroidGirthBinomialLayer_forall_eq_iff {α : Type*} [Fintype α] (M : Matroid α) (c p d : ℕ)
    (hn : M.E.toFinset.card = c+p+d) (hr : M.eRank.toNat = p+d)
    (hG : matroidGirth M = ((p+1 : ℕ) : ℕ∞)) :
    (∀ k ≤ p+d, matroidIndependentLayerCount M k = matroidGirthBinomialLayer c p d k) ↔
      Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c p d)) := by
  constructor
  · intro h
    have hb := h (p+d) le_rfl
    rw [← matroidGirthLayerPolynomial_coeff_eq_binomialLayer, matroidGirthLayerPolynomial_coeff_rank] at hb
    have hc : M✶.eRank.toNat = c := by
      have he := matroidRank_add_dual_rank M
      omega
    obtain ⟨C,hC,_⟩ := matroidExists_circuit_card_of_girth M (p+1) hG
    have hpos : 0 < c := hc ▸ (matroidCircuitFinsets_nonempty_iff_dual_rank_pos M).mp ⟨C,hC⟩
    exact matroidFixedGirthCandidate_groundIso_of_coloop_lower M c p d hpos hn hc hG
      (matroidGirthMinimumBasis_coloops M c p d hn hr (smallSetsIndependent_of_girth M p hG) hb)
  · rintro ⟨e⟩ k _
    rw [e.independentLayerCount_eq, matroidFixedGirthCandidate_layerCount,
      matroidGirthLayerPolynomial_coeff_eq_binomialLayer]

/-- The face contribution grouped by independent sets of each size, with
indices above the matroid rank omitted. -/
theorem matroidFaceSizeSphereCount_eq_layerSum {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) :
    faceSizeSphereCount (matroidIndependenceFamily M) =
      ∑ k ∈ Finset.range (M.eRank.toNat+1),
        matroidIndependentLayerCount M k * (k.choose 3 + (k-1).choose 3) := by
  let F := (matroidIndependenceFamily M).toFinset
  let w (k : ℕ) := k.choose 3 + (k-1).choose 3
  have hm : (F : Set (Finset α)).MapsTo Finset.card (Finset.range (M.eRank.toNat+1)) := by
    intro I hI
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (matroidIndep_card_le_rank M I (by simpa [F] using hI)))
  change ∑ I ∈ F, w I.card = _
  rw [← Finset.sum_fiberwise_of_maps_to' hm w]
  simp [F, w, matroidIndependentLayerCount, matroidIndependentLayerFinsets]

private theorem independentSetCount_ge_pow_of_independent {α : Type*} [Fintype α]
    (M : Matroid α) (I : Finset α) (hI : M.Indep (I : Set α)) :
    2^I.card ≤ matroidIndependentSetCount M := by
  have hs : I.powerset ⊆ (matroidIndependenceFamily M).toFinset := by
    intro J hJ
    exact Set.mem_toFinset.mpr (hI.subset (Finset.coe_subset.mpr (Finset.mem_powerset.mp hJ)))
  simpa only [Finset.card_powerset, matroidIndependentSetCount] using Finset.card_le_card hs

/-- The closure contraction of a circuit has at least all subsets of a
basis complement to the circuit's rank. -/
theorem matroidCircuitContractionCount_ge_pow {α : Type*} [Fintype α]
    (M : Matroid α) (C : Finset α) (hC : M.IsCircuit (C : Set α)) :
    2^(M.eRank.toNat - (C.card-1)) ≤ matroidCircuitContractionCount M C := by
  obtain ⟨e, he⟩ := hC.nonempty
  let D := (C : Set α) \ {e}
  let F := M.closure (C : Set α)
  have hD : M.IsBasis D (C : Set α) := hC.sdiff_singleton_isBasis he
  have hDF : M.IsBasis D F := hD.isBasis_closure_right
  obtain ⟨B,hB,hDB⟩ := hD.indep.exists_isBase_superset
  have hBF : B ∩ F = D := hDF.inter_eq_of_subset_indep hDB hB.indep
  have hdiff : B \ F = B \ D := by
    rw [← hBF, Set.inter_comm B F, Set.sdiff_inter_self_eq_sdiff]
  have hI : (M ／ F).Indep (B \ F) := by
    apply hDF.contract_indep_iff.mpr
    refine ⟨hB.indep.subset (Set.union_subset Set.sdiff_subset hDB), Set.disjoint_sdiff_right⟩
  have hBcard : B.toFinset.card = M.eRank.toNat := by
    simpa [Set.encard_eq_coe_toFinset_card] using congrArg ENat.toNat hB.encard_eq_eRank
  have hDcard : D.toFinset.card = C.card-1 := by
    have hcoe : (C.erase e : Set α) = D := Finset.coe_erase _ _
    rw [← Set.toFinset_congr hcoe, Finset.toFinset_coe, Finset.card_erase_of_mem he]
  have hcard : (B \ F).toFinset.card = M.eRank.toNat - (C.card-1) := by
    rw [Set.toFinset_congr hdiff, Set.toFinset_sdiff, Finset.card_sdiff_of_subset (by simpa using hDB), hBcard, hDcard]
  rw [← hcard]
  exact independentSetCount_ge_pow_of_independent (M ／ F) (B \ F).toFinset (by simpa using hI)

/-- The explicit fixed-girth lower bound adds the contribution of a shortest
circuit to the binomial lower bound for the face part. -/
theorem matroidSphereCount_ge_girthBinomialLayerSum {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (c p d : ℕ) (hn : M.E.toFinset.card = c+p+d) (hr : M.eRank.toNat = p+d)
    (hG : matroidGirth M = ((p+1 : ℕ) : ℕ∞)) :
    (∑ k ∈ Finset.range (p+d+1),
      matroidGirthBinomialLayer c p d k * (k.choose 3 + (k-1).choose 3)) + 2^d * p.choose 3 ≤
      explicitGlobalSphereCount (matroidIndependenceFamily M) := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula, matroidFaceSizeSphereCount_eq_layerSum, hr]
  apply add_le_add
  · exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (matroidGirthBinomialLayer_le M c p d k hn hr hG)
  · obtain ⟨C,hC,hcard⟩ := matroidExists_circuit_card_of_girth M (p+1) hG
    have h := matroidCircuitContractionCount_ge_pow M C ((mem_matroidCircuitFinsets _ _).mp hC)
    rw [hr, hcard, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h
    rw [mul_comm (2^d)]
    have hb := Finset.single_le_sum (f := fun C => (C.card-1).choose 3 * matroidCircuitContractionCount M C)
      (fun C _ => Nat.zero_le _) hC
    rw [hcard, Nat.add_sub_cancel] at hb
    exact (Nat.mul_le_mul_left _ h).trans hb

private theorem candidate_circuit_iff (c p d : ℕ) (C : Finset (Fin (c+p) ⊕ Fin d)) :
    C ∈ matroidCircuitFinsets (matroidFixedGirthCandidate c p d) ↔
      C.toLeft.card = p+1 ∧ C.toRight = ∅ := by
  let K := matroidFixedGirthCandidate c p d
  constructor
  · intro hC
    have hl : ¬ C.toLeft.card ≤ p := fun h => ((mem_matroidCircuitFinsets K C).mp hC).not_indep
      ((matroidFixedGirthCandidate_indep_iff c p d C).mpr h)
    have hc := matroidFixedGirthCandidate_circuit_card c p d C hC
    have hadd := C.card_toLeft_add_card_toRight
    exact ⟨by omega, Finset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨hL, hR⟩
    apply (mem_matroidCircuitFinsets K C).mpr
    rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff]
    refine ⟨⟨?_, by simp [K]⟩, ?_⟩
    · exact fun h => by have := (matroidFixedGirthCandidate_indep_iff c p d C).mp h; omega
    · intro I hI
      have hs : I.toFinset ⊂ C := Finset.coe_ssubset.mp (by simpa only [Set.coe_toFinset] using hI)
      have hc : C.card = p+1 := by rw [← C.card_toLeft_add_card_toRight, hL, hR, card_empty, add_zero]
      have hli : I.toFinset.toLeft.card ≤ I.toFinset.card := Finset.card_toLeft_le
      have hi' : K.Indep (I.toFinset : Set (Fin (c+p) ⊕ Fin d)) :=
        (matroidFixedGirthCandidate_indep_iff c p d I.toFinset).mpr (by have := Finset.card_lt_card hs; omega)
      simpa only [Set.coe_toFinset] using hi'

/-- The uniform/free candidate has exactly one circuit for every choice
of `p+1` elements in its uniform summand. -/
theorem matroidFixedGirthCandidate_circuitCount (c p d : ℕ) :
    (matroidCircuitFinsets (matroidFixedGirthCandidate c p d)).card = (c+p).choose (p+1) := by
  let f (J : Finset (Fin (c+p))) := J.disjSum (∅ : Finset (Fin d))
  have he : matroidCircuitFinsets (matroidFixedGirthCandidate c p d) =
      ((Finset.univ : Finset (Fin (c+p))).powersetCard (p+1)).image f := by
    ext C
    rw [candidate_circuit_iff, Finset.mem_image]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨C.toLeft, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL⟩, ?_⟩
      exact Finset.disjSum_eq_iff.mpr ⟨rfl,hR.symm⟩
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨by simpa only [f, Finset.toLeft_disjSum] using (Finset.mem_powersetCard.mp hJ).2,
        by simp only [f, Finset.toRight_disjSum]⟩
  have hf : Function.Injective f := by
    intro J T h
    simpa only [f, Finset.toLeft_disjSum] using congrArg Finset.toLeft h
  rw [he, Finset.card_image_of_injective _ hf, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Each circuit closure contraction of the candidate has exactly `2^d`
independent sets. The closure contains the whole uniform summand. -/
theorem matroidFixedGirthCandidate_circuitContractionCount (c p d : ℕ) (C : Finset (Fin (c+p) ⊕ Fin d))
    (hC : C ∈ matroidCircuitFinsets (matroidFixedGirthCandidate c p d)) :
    matroidCircuitContractionCount (matroidFixedGirthCandidate c p d) C = 2^d := by
  let K := matroidFixedGirthCandidate c p d
  have hCircuit := (mem_matroidCircuitFinsets K C).mp hC
  have hcard := matroidFixedGirthCandidate_circuit_card c p d C hC
  have hR := ((candidate_circuit_iff c p d C).mp hC).2
  have hlow := matroidCircuitContractionCount_ge_pow K C hCircuit
  rw [show K.eRank = ((p+d : ℕ) : ℕ∞) from matroidFixedGirthCandidate_rank c p d,
    ENat.toNat_natCast, hcard,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hlow
  apply le_antisymm _ hlow
  have hleft (x : Fin (c+p)) : Sum.inl x ∈ K.closure (C : Set (Fin (c+p) ⊕ Fin d)) := by
    by_cases hx : Sum.inl x ∈ C
    · exact K.mem_closure_of_mem hx hCircuit.subset_ground
    · obtain ⟨e,he⟩ := hCircuit.nonempty
      let D := C.erase e
      have hD : K.Indep (D : Set (Fin (c+p) ⊕ Fin d)) := by
        simpa only [D, Finset.coe_erase] using (hCircuit.sdiff_singleton_isBasis he).indep
      have hDC : D ⊆ C := Finset.erase_subset _ _
      have hright : D.toRight = ∅ := by
        apply Finset.subset_empty.mp
        exact (Finset.toRight_monotone hDC).trans_eq hR
      have hDcard : D.card = p := by
        change (C.erase e).card = p
        rw [Finset.card_erase_of_mem he, hcard, Nat.add_sub_cancel]
      have hDL : D.toLeft.card = p := by
        have hs := D.card_toLeft_add_card_toRight
        simp only [hright, Finset.card_empty, add_zero] at hs
        exact hs.trans hDcard
      have hxi : x ∉ D.toLeft := fun h => hx (hDC (Finset.mem_toLeft.mp h))
      have hdep : K.Dep (insert (Sum.inl x) (D : Set (Fin (c+p) ⊕ Fin d))) := by
        rw [← Finset.coe_insert, Matroid.dep_iff, matroidFixedGirthCandidate_indep_iff,
          Finset.toLeft_insert_inl, Finset.card_insert_of_notMem hxi, hDL]
        exact ⟨by omega, by simp [K]⟩
      exact K.closure_subset_closure (Finset.coe_subset.mpr hDC) ((hD.insert_dep_iff.mp hdep).1)
  let R : Finset (Fin (c+p) ⊕ Fin d) := Finset.univ.image Sum.inr
  have hRcard : R.card = d := by
    change ((Finset.univ : Finset (Fin d)).image (Sum.inr : Fin d → Fin (c+p) ⊕ Fin d)).card = d
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hsub : (matroidIndependenceFamily (K ／ K.closure (C : Set (Fin (c+p) ⊕ Fin d)))).toFinset ⊆ R.powerset := by
    intro I hI
    apply Finset.mem_powerset.mpr
    intro x hx
    have hi := (mem_matroidIndependenceFamily _ _).mp (Set.mem_toFinset.mp hI)
    have hground := hi.subset_ground (show x ∈ (I : Set (Fin (c+p) ⊕ Fin d)) from hx)
    rw [Matroid.contract_ground] at hground
    cases x with
    | inl x => exact (hground.2 (hleft x)).elim
    | inr y => exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simpa only [matroidCircuitContractionCount, matroidIndependentSetCount, Finset.card_powerset, hRcard] using
    Finset.card_le_card hsub

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

/-- The exact sphere count of the fixed-girth minimizer in closed
binomial form. -/
theorem matroidFixedGirthCandidate_sphereCount_eq_binomialLayerSum (c p d : ℕ) :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c p d)) =
      (∑ k ∈ Finset.range (p+d+1),
        matroidGirthBinomialLayer c p d k * (k.choose 3 + (k-1).choose 3)) +
      (c+p).choose (p+1) * p.choose 3 * 2^d := by
  rw [matroidExplicitGlobalSphereCount_circuitFormula, matroidFaceSizeSphereCount_eq_layerSum,
    matroidFixedGirthCandidate_rank, ENat.toNat_natCast]
  simp only [matroidFixedGirthCandidate_layerCount, matroidGirthLayerPolynomial_coeff_eq_binomialLayer]
  congr 1
  have h (C : Finset (Fin (c+p) ⊕ Fin d)) (hC : C ∈ matroidCircuitFinsets (matroidFixedGirthCandidate c p d)) :
      (C.card-1).choose 3 * matroidCircuitContractionCount (matroidFixedGirthCandidate c p d) C =
        p.choose 3 * 2^d := by
    rw [matroidFixedGirthCandidate_circuit_card c p d C hC, Nat.add_sub_cancel,
      matroidFixedGirthCandidate_circuitContractionCount c p d C hC]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, matroidFixedGirthCandidate_circuitCount, mul_assoc]
  norm_cast

/-- At every positive finite girth, the minimum is the explicit binomial
face count plus the full circuit contribution of the uniform/free candidate. -/
theorem matroidSphereCount_fixedGirth_minimum_binomial {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (g : ℕ) (hg : 0 < g) (hG : matroidGirth M = (g : ℕ∞)) :
    let c := M✶.eRank.toNat
    let p := g-1
    let d := M.eRank.toNat-p
    let bstar := (∑ k ∈ Finset.range (p+d+1),
      matroidGirthBinomialLayer c p d k * (k.choose 3 + (k-1).choose 3)) +
      (c+p).choose (p+1) * p.choose 3 * 2^d
    let b := explicitGlobalSphereCount (matroidIndependenceFamily M)
    bstar ≤ b ∧ (b = bstar ↔ M.eRank.toNat < 3 ∨
      Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c p d))) := by
  have h := matroidSphereCount_fixedGirth_minimum_all M g hg hG
  dsimp only at h ⊢
  rw [matroidFixedGirthCandidate_sphereCount_eq_binomialLayerSum] at h
  exact ⟨by exact_mod_cast h.1, by simpa only [Nat.cast_inj] using h.2⟩

/-- A corank-one matroid has a unique circuit, since its whole ground set
has nullity one. -/
theorem matroidCircuitFinsets_singleton_of_dual_rank_one {α : Type*} [Fintype α]
    (M : Matroid α) (hc : M✶.eRank.toNat = 1) : ∃ C, matroidCircuitFinsets M = {C} := by
  have hn := matroidRank_add_dual_rank M
  have hE : M.E.toFinset ∈ matroidNullityOneFinsets M := by
    rw [mem_matroidNullityOneFinsets, matroidFinsetRank_ground]
    exact ⟨Subset.rfl, by omega⟩
  obtain ⟨C,hC,hu⟩ := matroidNullityOne_existsUnique_circuit M hE
  refine ⟨C, ?_⟩
  ext D
  rw [mem_matroidCircuitFinsets, Finset.mem_singleton]
  exact ⟨fun hD => hu D ⟨by simpa using hD.subset_ground, hD⟩, fun h => h ▸ hC.2⟩

/-- At corank one, finite girth fixes the ground isomorphism type in every rank. -/
theorem matroidFixedGirthCandidate_groundIso_of_dual_rank_one {α : Type*} [Fintype α]
    (M : Matroid α) (hc : M✶.eRank.toNat = 1) (p : ℕ)
    (hG : matroidGirth M = ((p+1 : ℕ) : ℕ∞)) :
    Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate 1 p (M.eRank.toNat-p))) := by
  obtain ⟨C,hC,hCard⟩ := matroidExists_circuit_card_of_girth M (p+1) hG
  obtain ⟨D,hD⟩ := matroidCircuitFinsets_singleton_of_dual_rank_one M hc
  have huniq : matroidCircuitFinsets M = {C} := by
    have hm : C ∈ ({D} : Finset (Finset α)) := hD ▸ hC
    rw [hD, Finset.mem_singleton.mp hm]
  have hCE : C ⊆ M.E.toFinset := by
    simpa using ((mem_matroidCircuitFinsets M C).mp hC).subset_ground
  have hsub : M.E.toFinset \ C ⊆ M.coloops.toFinset := by
    intro x hx
    obtain ⟨hxE,hxC⟩ := Finset.mem_sdiff.mp hx
    apply Set.mem_toFinset.mpr
    apply (Matroid.isColoop_iff_forall_notMem_isCircuit (Set.mem_toFinset.mp hxE)).mpr
    intro S hS hxS
    have hs : S.toFinset ∈ matroidCircuitFinsets M := by simpa using hS
    rw [huniq] at hs
    exact hxC (Finset.mem_singleton.mp hs ▸ Set.mem_toFinset.mpr hxS)
  have hn := matroidRank_add_dual_rank M
  have hsize := Finset.card_le_card hCE
  have hcol := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hCE, hCard] at hcol
  exact matroidFixedGirthCandidate_groundIso_of_coloop_lower M 1 p (M.eRank.toNat-p)
    (by decide) (by omega) hc hG (by omega)

/-- If the finite girth is rank plus one, the matroid is uniform on its actual ground. -/
theorem matroid_eq_finiteUniformMatroid_of_girth_eq_rank_succ {α : Type*} [Fintype α]
    (M : Matroid α) (hG : matroidGirth M = ((M.eRank.toNat+1 : ℕ) : ℕ∞)) :
    M = finiteUniformMatroid M.eRank.toNat M.E := by
  apply Matroid.ext_indep (by rw [finiteUniformMatroid_ground])
  intro S hS
  rw [finiteUniformMatroid_indep_iff, and_iff_right hS]
  constructor
  · intro hI
    have hi := matroidIndep_card_le_rank M S.toFinset (by simpa using hI)
    simpa only [Set.ncard_eq_toFinset_card'] using hi
  · intro hcard
    have hI := smallSetsIndependent_of_girth M M.eRank.toNat hG S.toFinset
      (by simpa using hS) (by simpa only [Set.ncard_eq_toFinset_card'] using hcard)
    simpa only [Set.coe_toFinset] using hI

end
end DaisyRips
