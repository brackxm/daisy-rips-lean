/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.SmallGirth
import DaisyRips.Matroid.FlatBinomialMoments
import Mathlib.Data.Nat.Choose.Cast

open Finset Polynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- The achieved minimum for loopless matroids, with excess ground size c and rank r. -/
def matroidLooplessMinimum (c r : ℕ) : ℚ :=
  matroidBooleanBeta r + (c : ℚ) * (2 : ℚ)^(r - 3) * (r.choose 3 : ℚ)

/-- The achieved minimum for simple matroids, with excess ground size c and rank r. -/
def matroidSimpleMinimum (c r : ℕ) : ℚ :=
  matroidBooleanBeta r + (2 : ℚ)^r * c * ((r : ℚ) - 1) * ((r : ℚ) - 2) *
    ((r : ℚ) * c + 5 * r + 3 * c + 3) / 192

private theorem candidate_faceEnumerator (c p d : ℕ) :
    faceEnumerator (matroidIndependenceFamily (matroidFixedGirthCandidate c p d)) =
      (matroidGirthLayerPolynomial c p d).map (Nat.castRingHom ℚ) := by
  ext k
  rw [faceEnumerator, Polynomial.finsetSum_coeff, Polynomial.coeff_map,
    ← matroidFixedGirthCandidate_layerCount c p d k]
  simp only [Polynomial.coeff_X_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    matroidIndependentLayerCount, matroidIndependentLayerFinsets]
  simp [eq_comm]

private theorem candidate_sphere_of_smallUniformRank (c p d : ℕ) (hp : p ≤ 2) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c p d)) : ℚ) =
      faceSpherePolynomialValue ((matroidGirthLayerPolynomial c p d).map (Nat.castRingHom ℚ)) := by
  have hc : (∑ C ∈ matroidCircuitFinsets (matroidFixedGirthCandidate c p d),
      (C.card - 1).choose 3 * matroidCircuitContractionCount (matroidFixedGirthCandidate c p d) C) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    rw [matroidFixedGirthCandidate_circuit_card c p d C hC,
      Nat.choose_eq_zero_of_lt (by omega : p + 1 - 1 < 3), zero_mul]
  rw [matroidExplicitGlobalSphereCount_circuitFormula, hc, add_zero,
    faceSizeSphereCount_eq_faceSpherePolynomialValue, candidate_faceEnumerator]
  simp [mem_matroidIndependenceFamily]

private theorem layerPolynomial_uniformRank_one (c d : ℕ) :
    (matroidGirthLayerPolynomial c 1 d).map (Nat.castRingHom ℚ) =
      (1 + X)^(d+1) + C (c : ℚ) * X * (1 + X)^d := by
  induction c with
  | zero =>
    simp [matroidGirthLayerPolynomial_zero_corank, Nat.add_comm]
  | succ c ih =>
    rw [matroidGirthLayerPolynomial_pascal c 0 d,
      matroidGirthLayerPolynomial_zero_uniformRank, Polynomial.map_add, Polynomial.map_mul, ih]
    simp only [Polynomial.map_X, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring

private theorem layerPolynomial_uniformRank_two (c d : ℕ) :
    (matroidGirthLayerPolynomial c 2 d).map (Nat.castRingHom ℚ) =
      (1 + X)^(d+2) + C (c : ℚ) * X * (1 + X)^(d+1) +
        C (((c+1).choose 2 : ℕ) : ℚ) * X^2 * (1 + X)^d := by
  induction c with
  | zero =>
    simp [matroidGirthLayerPolynomial_zero_corank, Nat.add_comm]
  | succ c ih =>
    rw [matroidGirthLayerPolynomial_pascal c 1 d,
      Polynomial.map_add, Polynomial.map_mul, ih, layerPolynomial_uniformRank_one,
      Nat.choose_succ_succ (c+1) 1, Nat.choose_one_right]
    simp only [Polynomial.map_X, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring

private theorem faceSphereLinearValue_C_mul (a : ℚ) (P : Polynomial ℚ) :
    faceSphereLinearValue (C a * P) = a * faceSphereLinearValue P := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem shifted_one_faceValue (d : ℕ) :
    faceSphereLinearValue (X * (1 + X)^d) =
      (2 : ℚ)^(d+1-3) * ((d+1).choose 3 : ℚ) := by
  have hl := faceSphereLinearValue_shiftedBinomial 1 d
  simp only [pow_one] at hl
  rw [hl]
  rcases d with _ | _ | d
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  have hch := congrArg (fun n : ℕ => (n : ℚ))
    (Nat.descFactorial_eq_factorial_mul_choose (d + 2 + 1) 3)
  have hd : (((d + 2 + 1 : ℕ).descFactorial 3) : ℚ) =
      ((d : ℚ) + 3) * ((d : ℚ) + 2) * ((d : ℚ) + 1) := by
    change (((d + 1 + 1 + 1 : ℕ).descFactorial 3) : ℚ) = _
    simp only [Nat.descFactorial, Nat.add_sub_cancel, Nat.sub_zero, mul_one,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSubDiff]
    ring
  have hc : (((d+2+1).choose 3 : ℕ) : ℚ) =
      ((d : ℚ) + 3) * ((d : ℚ) + 2) * ((d : ℚ) + 1) / 6 := by
    norm_num only [Nat.cast_mul, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat] at hch
    rw [hd] at hch
    linarith
  change _ = (2 : ℚ)^d * (((d+2+1).choose 3 : ℕ) : ℚ)
  rw [hc]
  simp only [Nat.cast_add, pow_succ]
  ring

/-- The fixed-rank candidate with only loops and coloops attains the Boolean value. -/
theorem matroidFixedGirthCandidate_unrestricted_value (c r : ℕ) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c 0 r)) : ℚ) =
      matroidBooleanBeta r := by
  rw [candidate_sphere_of_smallUniformRank c 0 r (by decide),
    matroidGirthLayerPolynomial_zero_uniformRank]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
  exact faceSpherePolynomialValue_boolean r

/-- The fixed-rank loopless candidate attains the Boolean value plus the linear penalty. -/
theorem matroidFixedGirthCandidate_loopless_value (c d : ℕ) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c 1 d)) : ℚ) =
      matroidLooplessMinimum c (d+1) := by
  rw [candidate_sphere_of_smallUniformRank c 1 d (by decide), layerPolynomial_uniformRank_one,
    faceSpherePolynomialValue_eq_one_add_linear, map_add, mul_assoc, faceSphereLinearValue_C_mul,
    shifted_one_faceValue, ← add_assoc, ← faceSpherePolynomialValue_eq_one_add_linear,
    faceSpherePolynomialValue_boolean, matroidLooplessMinimum]
  ring

/-- The exact cost of simplicity relative to the loopless candidate. -/
theorem matroidFixedGirthCandidate_simple_sub_loopless (c d : ℕ) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c 2 d)) : ℚ) -
      (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c 1 (d+1))) : ℚ) =
      (2 : ℚ)^(d+2) / 192 * c * ((c : ℚ)+1) * ((d : ℚ)+1) * d * ((d : ℚ)+5) := by
  rw [candidate_sphere_of_smallUniformRank c 2 d (by decide),
    candidate_sphere_of_smallUniformRank c 1 (d+1) (by decide),
    layerPolynomial_uniformRank_two, layerPolynomial_uniformRank_one]
  change faceSpherePolynomialValue
      ((1 + X)^(d+2) + C (c : ℚ) * X * (1 + X)^(d+1) +
        C (((c+1).choose 2 : ℕ) : ℚ) * X^2 * (1 + X)^d) -
      faceSpherePolynomialValue ((1 + X)^(d+2) + C (c : ℚ) * X * (1 + X)^(d+1)) = _
  rw [faceSpherePolynomialValue_eq_one_add_linear, faceSpherePolynomialValue_eq_one_add_linear,
    map_add, add_sub_add_left_eq_sub, add_sub_cancel_left, mul_assoc, faceSphereLinearValue_C_mul,
    faceSphereLinearValue_shiftedBinomial, Nat.cast_choose_two]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  ring

/-- The rank-two uniform summand gives the attained quadratic simple minimum. -/
theorem matroidFixedGirthCandidate_simple_value (c d : ℕ) :
    (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c 2 d)) : ℚ) =
      matroidSimpleMinimum c (d+2) := by
  have h := matroidFixedGirthCandidate_simple_sub_loopless c d
  rw [matroidFixedGirthCandidate_loopless_value, matroidLooplessMinimum] at h
  have hmoment := faceSphereLinearValue_shiftedBinomial 1 (d+1)
  simp only [pow_one] at hmoment
  have hlin := (shifted_one_faceValue (d+1)).symm.trans hmoment
  change (explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c 2 d)) : ℚ) -
      (matroidBooleanBeta (d+2) + (c : ℚ) * (2 : ℚ)^(d+2-3) * ((d+2).choose 3 : ℚ)) = _ at h
  rw [mul_assoc, hlin] at h
  unfold matroidSimpleMinimum
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_succ] at h ⊢
  linear_combination h

theorem matroidBooleanBeta_eq_sum (r : ℕ) :
    matroidBooleanBeta r =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℚ) *
        ((k.choose 3 : ℚ) + ((k - 1).choose 3 : ℚ)) := by
  rw [← matroidFixedGirthCandidate_unrestricted_value 0 r,
    matroidFixedGirthCandidate_sphereCount_of_small_uniformRank 0 0 r (by decide),
    matroidGirthLayerPolynomial_zero_uniformRank]
  simp [Polynomial.coeff_one_add_X_pow]

theorem matroidSimpleMinimum_rank_three (c : ℕ) :
    matroidSimpleMinimum c 3 = (((c+2).choose 2 : ℕ) : ℚ) := by
  rw [matroidSimpleMinimum, matroidBooleanBeta, Nat.cast_choose_two]
  norm_num [Nat.cast_add]
  ring

theorem matroidSmallSetsIndependent_fixedGirthCandidate (c p d : ℕ) :
    matroidSmallSetsIndependent (matroidFixedGirthCandidate c p d) p :=
  fun I _ hI => (matroidFixedGirthCandidate_indep_iff c p d I).mpr (Finset.card_toLeft_le.trans hI)

private theorem free_groundIso {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hM : M.Indep M.E) (hN : N.Indep N.E) (hcard : M.E.toFinset.card = N.E.toFinset.card) :
    Nonempty (MatroidGroundIso M N) := by
  let e : M.E ≃ N.E := Fintype.equivOfCardEq (by simpa only [Set.toFinset_card] using hcard)
  refine ⟨MatroidGroundIso.ofIndepEquiv M N e (fun I => ?_)⟩
  simp only [Matroid.restrictSubtype_indep_iff]
  constructor
  · intro _
    apply hN.subset
    rintro a ⟨x, _, hx⟩
    exact hx ▸ x.2
  · intro _
    apply hM.subset
    rintro a ⟨x, _, hx⟩
    exact hx ▸ x.2

private theorem ground_indep_of_dual_rank_zero {α : Type*} [Fintype α]
    (M : Matroid α) (h : M✶.eRank = 0) : M.Indep M.E :=
  Matroid.ground_indep_iff_eq_freeOn.mpr
    (matroid_eq_freeOn_of_girth_eq_top M ((matroidGirth_eq_top_iff_dual_rank_zero M).mpr h))

private theorem circuits_card_of_coloops_ge {α : Type*} [Fintype α] (M : Matroid α)
    {p d : ℕ} (hr : M.eRank.toNat = p + d)
    (hsmall : matroidSmallSetsIndependent M p) (hcoloops : d ≤ M.coloops.toFinset.card)
    (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) :
    C.card = p + 1 := by
  have hc := (mem_matroidCircuitFinsets M C).mp hC
  have hl : p + 1 ≤ C.card := by
    by_contra! h
    exact hc.not_indep (hsmall C (by simpa using hc.subset_ground) (by omega))
  obtain ⟨a, ha⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have hi := hc.sdiff_singleton_indep (show a ∈ (C : Set α) from ha)
  have hu : M.Indep (↑(C.erase a ∪ M.coloops.toFinset) : Set α) := by
    rw [Finset.coe_union, Set.coe_toFinset, Matroid.union_coloops_indep_iff]
    simpa only [Finset.coe_erase] using hi
  have hd : Disjoint (C.erase a) M.coloops.toFinset := by
    rw [← Finset.disjoint_coe, Set.coe_toFinset]
    exact hc.disjoint_coloops.mono_left (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have h := matroidIndep_card_le_rank M (C.erase a ∪ M.coloops.toFinset) hu
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem ha, hr] at h
  omega

/-- Among matroids of rank p+d, corank c, and with every ground set of size
at most p independent, the uniform/free candidate attains the minimum.
At rank at least three, equality determines the ground isomorphism type. -/
theorem matroidSphereCount_candidate_minimum_of_smallSetsIndependent {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (c p d : ℕ)
    (hn : M.E.toFinset.card = c+p+d) (hr : M.eRank.toNat = p+d)
    (hs : matroidSmallSetsIndependent M p) :
    let K := matroidFixedGirthCandidate c p d
    (explicitGlobalSphereCount (matroidIndependenceFamily K) : ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily K) : ℚ) ↔
      M.eRank.toNat < 3 ∨ Nonempty (MatroidGroundIso M K)) := by
  let K := matroidFixedGirthCandidate c p d
  have hK : K.E.toFinset.card = M.E.toFinset.card :=
    (matroidFixedGirthCandidate_ground_card c p d).trans hn.symm
  have hMc (C : Finset α) (hC : C ∈ matroidCircuitFinsets M) : p+1 ≤ C.card := by
    have hc := (mem_matroidCircuitFinsets M C).mp hC
    by_contra! h
    exact hc.not_indep (hs C (by simpa using hc.subset_ground) (by omega))
  have hL (k : ℕ) : matroidIndependentLayerCount K k ≤ matroidIndependentLayerCount M k := by
    rw [show matroidIndependentLayerCount K k = (matroidGirthLayerPolynomial c p d).coeff k from
      matroidFixedGirthCandidate_layerCount c p d k]
    exact matroidGirthLayerPolynomial_coeff_le M c p d hn hr hs k
  have hKc := matroidFixedGirthCandidate_circuit_card c p d
  have hcmp := matroidSphereCount_le_of_independentLayerCounts_of_girth M K hK hMc hKc hL
  have hkr : K.eRank.toNat = p+d := by
    rw [show K.eRank = ((p+d : ℕ) : ℕ∞) from matroidFixedGirthCandidate_rank c p d,
      ENat.toNat_natCast]
  have hcr : M✶.eRank.toNat = c := by
    have h := matroidRank_add_dual_rank M
    omega
  have hbase : matroidIndependentLayerCount K (p+d) = (c+p).choose p := by
    rw [show matroidIndependentLayerCount K (p+d) = (matroidGirthLayerPolynomial c p d).coeff (p+d) from
      matroidFixedGirthCandidate_layerCount c p d (p+d), matroidGirthLayerPolynomial_coeff_rank]
  refine ⟨hcmp.1, ?_, ?_⟩
  · intro he
    by_cases hlt : M.eRank.toNat < 3
    · exact Or.inl hlt
    right
    have hb := (hcmp.2 he.symm (p+d) (by omega) (by omega)).symm.trans hbase
    have hd := matroidGirthMinimumBasis_coloops M c p d hn hr hs hb
    by_cases hz : c = 0
    · have hMdual : M✶.eRank = 0 := by
        rw [← matroidRank_natCast M✶, hcr, hz]
        simp
      have hKdual : K✶.eRank = 0 := by simp [K, matroidFixedGirthCandidate_dual_rank, hz]
      exact free_groundIso M K (ground_indep_of_dual_rank_zero M hMdual)
        (ground_indep_of_dual_rank_zero K hKdual) hK.symm
    · have hc := Nat.pos_of_ne_zero hz
      have hcircuits := circuits_card_of_coloops_ge M hr hs hd
      have hg : matroidGirth M = ((p+1 : ℕ) : ℕ∞) := by
        obtain ⟨C, hC⟩ := (matroidCircuitFinsets_nonempty_iff_dual_rank_pos M).mpr (by rwa [hcr])
        apply le_antisymm
        · have hle := matroidGirth_le_circuit_card M C ((mem_matroidCircuitFinsets M C).mp hC)
          rwa [hcircuits C hC] at hle
        · exact Finset.le_inf_iff.mpr (fun C hC => by rw [hcircuits C hC])
      exact matroidFixedGirthCandidate_groundIso_of_coloop_lower M c p d hc hn hcr hg hd
  · rintro (hlt | hIso)
    · rw [matroidSphereCount_eq_zero_of_rank_lt_three M hlt,
        matroidSphereCount_eq_zero_of_rank_lt_three K (by omega)]
    · obtain ⟨e⟩ := hIso
      have hb := (e.independentLayerCount_eq (p+d)).trans hbase
      have hd := matroidGirthMinimumBasis_coloops M c p d hn hr hs hb
      have hrev := matroidSphereCount_le_of_independentLayerCounts_of_girth K M hK.symm
        (fun C hC => (hKc C hC).ge) (circuits_card_of_coloops_ge M hr hs hd)
        (fun k => (e.independentLayerCount_eq k).le)
      exact le_antisymm hrev.1 hcmp.1

/-- The Boolean lower bound and its equality cases for arbitrary finite matroids. -/
theorem matroidSphereCount_fixedRank_minimum {α : Type*} [Fintype α] [LinearOrder α] (M : Matroid α) :
    let r := M.eRank.toNat
    let c := M✶.eRank.toNat
    matroidBooleanBeta r ≤ (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) = matroidBooleanBeta r ↔
      r < 3 ∨ Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c 0 r))) := by
  let r := M.eRank.toNat
  let c := M✶.eRank.toNat
  have hn := matroidRank_add_dual_rank M
  have hs : matroidSmallSetsIndependent M 0 := by
    intro I _ hI
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hI), Finset.coe_empty]
    exact M.empty_indep
  have hh := matroidSphereCount_candidate_minimum_of_smallSetsIndependent M c 0 r (by
    rw [add_zero, add_comm]
    exact hn.symm) (by simp [r]) hs
  simpa only [matroidFixedGirthCandidate_unrestricted_value] using hh

theorem matroidSmallSetsIndependent_one_of_loopless {α : Type*} [Fintype α] (M : Matroid α)
    (h : M.Loopless) : matroidSmallSetsIndependent M 1 := by
  intro I hI hk
  by_cases hz : I.card = 0
  · rw [Finset.card_eq_zero.mp hz, Finset.coe_empty]
    exact M.empty_indep
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
    have ha : a ∈ M.E := Set.mem_toFinset.mp (hI (Finset.mem_singleton_self a))
    simpa only [Finset.coe_singleton] using (Matroid.loopless_iff_forall_isNonloop.mp h a ha).indep

theorem matroidLoopless_ground_eq_empty_of_rank_zero {α : Type*} [Fintype α] (M : Matroid α)
    (h : M.Loopless) (hr : M.eRank.toNat = 0) : M.E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hi := (Matroid.loopless_iff_forall_isNonloop.mp h a ha).indep
  have hle := matroidIndep_card_le_rank M {a} (by simpa using hi)
  simp [hr] at hle

/-- At positive rank the loopless minimum is the stated linear correction. -/
theorem matroidSphereCount_loopless_minimum {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (h : M.Loopless) (hr : 1 ≤ M.eRank.toNat) :
    matroidLooplessMinimum M✶.eRank.toNat M.eRank.toNat ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  let c := M✶.eRank.toNat
  let d := M.eRank.toNat - 1
  have hn := matroidRank_add_dual_rank M
  have hN : M.E.toFinset.card = c+1+d := by dsimp [c,d]; omega
  have hr' : M.eRank.toNat = 1+d := by dsimp [d]; omega
  have hh := (matroidSphereCount_candidate_minimum_of_smallSetsIndependent M c 1 d hN hr'
    (matroidSmallSetsIndependent_one_of_loopless M h)).1
  rw [matroidFixedGirthCandidate_loopless_value, show d+1 = M.eRank.toNat by omega] at hh
  exact hh

/-- The simple minimum is the stated quadratic correction at rank at least two. -/
theorem matroidSphereCount_simple_minimum {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hs : matroidSmallSetsIndependent M 2) (hr : 2 ≤ M.eRank.toNat) :
    matroidSimpleMinimum M✶.eRank.toNat M.eRank.toNat ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  let c := M✶.eRank.toNat
  let d := M.eRank.toNat - 2
  have hn := matroidRank_add_dual_rank M
  have hN : M.E.toFinset.card = c+2+d := by dsimp [c,d]; omega
  have hr' : M.eRank.toNat = 2+d := by dsimp [d]; omega
  have hh := (matroidSphereCount_candidate_minimum_of_smallSetsIndependent M c 2 d hN hr' hs).1
  rw [matroidFixedGirthCandidate_simple_value, show d+2 = M.eRank.toNat by omega] at hh
  exact hh

theorem matroidFixedGirthCandidate_loopless (c d : ℕ) :
    (matroidFixedGirthCandidate c 1 d).Loopless := by
  apply Matroid.loopless_iff_forall_isNonloop.mpr
  intro a ha
  have hi := matroidSmallSetsIndependent_fixedGirthCandidate c 1 d {a}
    (Finset.singleton_subset_iff.mpr (Set.mem_toFinset.mpr ha)) (by simp)
  have he : (matroidFixedGirthCandidate c 1 d).Indep ({a} : Set (Fin (c+1) ⊕ Fin d)) := by
    simpa only [Finset.coe_singleton] using hi
  exact he.isNonloop

private theorem simple_candidate_layer (c d k : ℕ) :
    ((matroidGirthLayerPolynomial c 2 d).coeff k : ℚ) =
      (d.choose k : ℚ) +
        (if 1 ≤ k then ((c : ℚ)+2) * (d.choose (k-1) : ℚ) else 0) +
        (if 2 ≤ k then ((c+2).choose 2 : ℚ) * (d.choose (k-2) : ℚ) else 0) := by
  have he : (matroidGirthLayerPolynomial c 2 d).map (Nat.castRingHom ℚ) =
      (1 + X)^d + C ((c : ℚ)+2) * (X^1 * (1 + X)^d) +
        C (((c+2).choose 2 : ℕ) : ℚ) * (X^2 * (1 + X)^d) := by
    rw [layerPolynomial_uniformRank_two,
      show (c+2).choose 2 = (c+1).choose 2 + (c+1) by
        rw [show c+2 = c+1+1 by rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]]
    simp only [pow_succ, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1,
      Polynomial.C_ofNat]
    ring
  have hc := congrArg (fun P : Polynomial ℚ => P.coeff k) he
  rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_pow_mul'] at hc
  simp only [Polynomial.coeff_one_add_X_pow, mul_ite, mul_zero] at hc
  exact hc

/-- The simple minimum in its layerwise binomial form, with out-of-range shifted
indices contributing zero. -/
theorem matroidSimpleMinimum_eq_sum (c d : ℕ) :
    matroidSimpleMinimum c (d+2) =
      ∑ k ∈ Finset.range (c+2+d+1),
        ((d.choose k : ℚ) +
          (if 1 ≤ k then ((c : ℚ)+2) * (d.choose (k-1) : ℚ) else 0) +
          (if 2 ≤ k then ((c+2).choose 2 : ℚ) * (d.choose (k-2) : ℚ) else 0)) *
        ((k.choose 3 : ℚ) + ((k-1).choose 3 : ℚ)) := by
  rw [← matroidFixedGirthCandidate_simple_value c d,
    matroidFixedGirthCandidate_sphereCount_of_small_uniformRank c 2 d (by decide)]
  simp only [simple_candidate_layer]

/-- At fixed rank the excess cost of simplicity relative to looplessness is quadratic. -/
theorem matroidSimpleMinimum_sub_loopless (c r : ℕ) (hr : 2 ≤ r) :
    matroidSimpleMinimum c r - matroidLooplessMinimum c r =
      (2 : ℚ)^r / 192 * c * ((c : ℚ)+1) * ((r : ℚ)-1) * ((r : ℚ)-2) * ((r : ℚ)+3) := by
  let d := r-2
  have he : r = d+2 := by dsimp [d]; omega
  rw [he, ← matroidFixedGirthCandidate_simple_value c d,
    show matroidLooplessMinimum c (d+2) = matroidLooplessMinimum c (d+1+1) from rfl,
    ← matroidFixedGirthCandidate_loopless_value c (d+1),
    matroidFixedGirthCandidate_simple_sub_loopless]
  push_cast
  ring

end
end DaisyRips
