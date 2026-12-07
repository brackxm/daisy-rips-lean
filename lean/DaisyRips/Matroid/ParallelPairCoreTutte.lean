/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ReducedCoreTutte
import DaisyRips.Matroid.TutteCircuitSpecializations
import DaisyRips.Matroid.UniformCoreTutte

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The uniform class hypothesis is equivalent to uniform independence on the
actual restriction obtained by removing loops and coloops. -/
theorem hasUniformCore_iff_reducedCore_uniform {α : Type*} [Fintype α] (M : Matroid α) :
    HasUniformCore M ↔
      ∀ I : Set α, (matroidReducedCore M).Indep I ↔
        I ⊆ (matroidReducedCore M).E ∧ I.ncard ≤ (matroidReducedCore M).eRank.toNat := by
  let R := (M.E \ M.loops) \ M.coloops
  have hR : matroidReducedCore M = M ↾ R := matroidReducedCore_eq_ground_restrict M
  have hRank := matroidReducedCore_rank M
  constructor
  · intro h I
    rw [hRank, hR, Matroid.restrict_indep_iff, Matroid.restrict_ground_eq, h I]
    constructor
    · rintro ⟨⟨_, hc⟩, hIR⟩
      have he : I \ M.coloops = I := Set.Subset.antisymm Set.sdiff_subset
        (fun _ ha => ⟨ha, (hIR ha).2⟩)
      exact ⟨hIR, he ▸ hc⟩
    · rintro ⟨hIR, hc⟩
      exact ⟨⟨hIR.trans Set.sdiff_subset,
        (Set.ncard_le_ncard Set.sdiff_subset).trans hc⟩, hIR⟩
  · intro h I
    rw [← hRank, hR, ← M.sdiff_coloops_indep_iff]
    specialize h (I \ M.coloops)
    rw [hR, Matroid.restrict_indep_iff, Matroid.restrict_ground_eq] at h
    have hsub (hI : I ⊆ M.E \ M.loops) : I \ M.coloops ⊆ R :=
      Set.sdiff_subset_sdiff_left hI
    constructor
    · intro hi
      have hind := M.sdiff_coloops_indep_iff.mp hi
      have hI : I ⊆ M.E \ M.loops :=
        fun _ hmem => ⟨hind.subset_ground hmem, Set.disjoint_left.mp hind.disjoint_loops hmem⟩
      exact ⟨hI, (h.mp ⟨hi, hsub hI⟩).2⟩
    · rintro ⟨hI, hc⟩
      exact (h.mpr ⟨hsub hI, hc⟩).1

/-- The class of uniform matroids with added loops and coloops is
minor-closed. A nonendpoint cyclic flat in a minor core would lift to
three distinct cyclic flats of the original uniform core. -/
theorem HasUniformCore.of_minor {α : Type*} [Fintype α] {M N : Matroid α}
    (hM : HasUniformCore M) (hNM : N ≤m M) : HasUniformCore N := by
  let P := matroidReducedCore M
  let Q := matroidReducedCore N
  have hP := (hasUniformCore_iff_reducedCore_uniform M).mp hM
  have endpoints (F : Set α) (hF : matroidIsCyclicFlat P F) : F = ∅ ∨ F = P.E := by
    by_cases h0 : F = ∅
    · exact Or.inl h0
    right
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h0
    obtain ⟨C, hCF, hC, _⟩ := hF.2 x hx
    have hr : P.eRank.toNat ≤ F.ncard := by
      have hlt : P.eRank.toNat < C.ncard :=
        lt_of_not_ge (fun h => hC.not_indep ((hP C).mpr ⟨hC.subset_ground, h⟩))
      exact hlt.le.trans (Set.ncard_le_ncard hCF)
    obtain ⟨B, hBF, hB⟩ := Set.exists_subset_card_eq hr
    have hi := (hP B).mpr ⟨hBF.trans hF.1.subset_ground, hB.le⟩
    have hb : P.IsBase B := by
      apply hi.isBase_of_maximal
      intro J hJ hBJ
      exact Set.eq_of_subset_of_ncard_le hBJ (((hP J).mp hJ).2.trans hB.ge)
    exact Set.Subset.antisymm hF.1.subset_ground
      (hb.closure_eq ▸ (P.closure_mono hBF).trans_eq hF.1.closure)
  have hQN : Q ≤m N := by
    rw [show Q = N ↾ ((N.E \ N.loops) \ N.coloops) from matroidReducedCore_eq_ground_restrict N]
    refine ⟨∅, N.E \ ((N.E \ N.loops) \ N.coloops), ?_⟩
    rw [Matroid.contract_empty, Matroid.delete_eq_restrict]
    congr 1
    ext x
    simp only [Set.mem_sdiff]
    tauto
  obtain ⟨f, _, hf⟩ := matroidCyclicFlats_lift_of_minor (hQN.trans hNM)
  let e := matroidReducedCore_cyclicFlatsOrderIso M
  apply (hasUniformCore_iff_reducedCore_uniform N).mpr
  intro I
  constructor
  · intro hI
    exact ⟨hI.subset_ground,
      ENat.toNat_le_toNat hI.encard_le_eRank ((Q.eRank_ne_top_iff).mpr inferInstance)⟩
  · rintro ⟨hI, hn⟩
    apply (Q.indep_iff_eRk_eq_encard_of_finite (Set.toFinite I)).mpr
    rw [matroid_eRk_eq_min_of_endpoint_cyclic_flats Q ?_ hI]
    · rw [min_eq_right]
      rw [← (Set.toFinite I).cast_ncard_eq, ← ENat.natCast_toNat ((Q.eRank_ne_top_iff).mpr inferInstance)]
      exact_mod_cast hn
    intro F hF
    have h0 : matroidIsCyclicFlat Q (∅ : Set α) := by
      have hL : Q.loops = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        change Q.IsLoop x at hx
        exact (matroidReducedCore_isNonloop N hx.mem_ground).not_isLoop hx
      simpa only [hL] using matroidIsCyclicFlat_loops Q
    have hE : matroidIsCyclicFlat Q Q.E := ⟨Q.ground_isFlat, matroidReducedCore_cyclic_ground N⟩
    let g (X : Set α) (hX : matroidIsCyclicFlat Q X) := e ⟨f X, (hf X hX).1⟩
    have same (X Y : Set α) (hX : matroidIsCyclicFlat Q X) (hY : matroidIsCyclicFlat Q Y)
        (he : (g X hX).val = (g Y hY).val) : X = Y := by
      have h := congrArg Subtype.val (e.injective (Subtype.ext he))
      change f X = f Y at h
      rw [← (hf X hX).2, h, (hf Y hY).2]
    have f0 := endpoints (g ∅ h0).val (g ∅ h0).prop
    have fF := endpoints (g F hF).val (g F hF).prop
    have fE := endpoints (g Q.E hE).val (g Q.E hE).prop
    by_cases hEq : (g ∅ h0).val = (g Q.E hE).val
    · have hEmpty : Q.E = ∅ := (same ∅ Q.E h0 hE hEq).symm
      exact Or.inr (hF.1.subset_ground.antisymm (hEmpty.symm ▸ Set.empty_subset F))
    rcases fF with h | h <;> rcases f0 with h' | h' <;> rcases fE with h'' | h''
    all_goals first
      | exact Or.inl (same F ∅ hF h0 (h.trans h'.symm))
      | exact Or.inr (same F Q.E hF hE (h.trans h''.symm))
      | exact False.elim (hEq (h'.trans h''.symm))

/-- A partition matroid with every block of size two and rank one.
The actual ground is the set of labeled pairs, and independence means
selecting at most one element of each pair. -/
structure ParallelPairPartition {α : Type*} (M : Matroid α) where
  blocks : ℕ
  label : M.E ≃ Fin blocks × Bool
  indep_iff (I : Set M.E) :
    (M.restrictSubtype M.E).Indep I ↔ Set.InjOn (Prod.fst ∘ label) I

/-- A ground isomorphism preserves the ranks, sizes, and order of cyclic flats. -/
def MatroidGroundIso.cyclicFlatConfigIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (i : MatroidGroundIso M N) : MatroidCyclicFlatConfigIso M N := by
  let e := matroidCyclicFlatConfigIso_mapEmbedding (M.restrictSubtype M.E) i.toEquiv.toEmbedding
  change MatroidCyclicFlatConfigIso (M.restrictSubtype M.E)
    ((M.restrictSubtype M.E).mapEquiv i.toEquiv) at e
  rw [i.map_eq] at e
  exact (matroidCyclicFlatConfigIso_restrictSubtype M).symm.trans
    (e.trans (matroidCyclicFlatConfigIso_restrictSubtype N))

private def parallelPairPartition_groundIso_of_tutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) (P : ParallelPairPartition M) (Q : ParallelPairPartition N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    MatroidGroundIso M N := by
  have hc := matroidGroundCard_eq_of_tutte_eq M N hT
  have nM := Fintype.card_congr P.label
  have nN := Fintype.card_congr Q.label
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card',
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at nM nN
  have hb : P.blocks = Q.blocks := by omega
  let e := P.label.trans ((Equiv.prodCongr (finCongr hb) (Equiv.refl Bool)).trans Q.label.symm)
  refine MatroidGroundIso.ofIndepEquiv M N e fun I => ?_
  rw [P.indep_iff, Q.indep_iff]
  have hlabel (x : M.E) : (Q.label (e x)).1 = finCongr hb (P.label x).1 := by simp [e]
  constructor
  · intro h a ha b hb' heq
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb'
    change (Q.label (e x)).1 = (Q.label (e y)).1 at heq
    rw [hlabel, hlabel] at heq
    exact congrArg e (h hx hy ((finCongr hb).injective heq))
  · intro h x hx y hy heq
    apply e.injective
    refine h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ?_
    change (Q.label (e x)).1 = (Q.label (e y)).1
    rw [hlabel, hlabel]
    exact congrArg (finCongr hb) heq

private theorem parallelPairPartition_singleton_indep {α : Type*} {M : Matroid α}
    (P : ParallelPairPartition M) {a : α} (ha : a ∈ M.E) : M.Indep ({a} : Set α) := by
  have h := (P.indep_iff ({⟨a, ha⟩} : Set M.E)).mpr (Set.injOn_singleton _ _)
  simpa only [Matroid.restrictSubtype_indep_iff, Set.image_singleton] using h

private theorem parallelPairPartition_paving_of_rank_le_two {α : Type*} [Fintype α]
    {M : Matroid α} (P : ParallelPairPartition M) (hR : M.eRank.toNat ≤ 2) :
    ∀ C, M.IsCircuit C → M.eRank ≤ C.encard := by
  intro C hC
  have hn : C.toFinset.card ≠ 0 := by
    simpa only [Finset.card_ne_zero, Set.toFinset_nonempty] using hC.nonempty
  have h1 : C.toFinset.card ≠ 1 := by
    intro he
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp he
    have hc : C = {a} := by
      simpa only [Set.coe_toFinset, Finset.coe_singleton] using congrArg (fun s : Finset α => (s : Set α)) ha
    exact hC.not_indep (hc ▸ parallelPairPartition_singleton_indep P (hC.subset_ground (hc.symm ▸ Set.mem_singleton a)))
  rw [← ENat.natCast_toNat (show M.eRank ≠ ⊤ by
    simpa only [← M.eRk_ground] using (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne),
    ← Set.Finite.cast_ncard_eq (Set.toFinite C), Set.ncard_eq_toFinset_card']
  exact_mod_cast (show M.eRank.toNat ≤ C.toFinset.card by omega)

private theorem parallelPairPartition_has_rank_one_pair {α : Type*} [Fintype α]
    {M : Matroid α} (P : ParallelPairPartition M) (hR : 0 < M.eRank.toNat) :
    ∃ S : Finset α, S ⊆ M.E.toFinset ∧ S.card = 2 ∧ matroidFinsetRank M S = 1 := by
  have hB : 0 < P.blocks := by
    by_contra! h
    have hzero : P.blocks = 0 := by omega
    have hGround : M.E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact Nat.not_lt_zero (P.label ⟨a, ha⟩).1.val (hzero ▸ (P.label ⟨a, ha⟩).1.isLt)
    rw [← M.eRk_ground, hGround, M.eRk_empty] at hR
    simp at hR
  let a := P.label.symm (⟨0,hB⟩, false)
  let b := P.label.symm (⟨0,hB⟩, true)
  have hab : a.val ≠ b.val := by
    intro h
    have he := congrArg (fun x => (P.label x).2) (Subtype.ext h : a = b)
    simp [a,b] at he
  let S : Finset α := {a.val,b.val}
  have hC : S.card = 2 := by simp [S, hab]
  have hnot : ¬ M.Indep (S : Set α) := by
    intro h
    have hi : (M.restrictSubtype M.E).Indep ({a,b} : Set M.E) := by
      simpa [Matroid.restrictSubtype_indep_iff, Set.image_insert_eq, S] using h
    have he := (P.indep_iff _).1 hi
      (show a ∈ ({a,b} : Set M.E) by simp) (show b ∈ ({a,b} : Set M.E) by simp) (by simp [a,b])
    exact hab (congrArg Subtype.val he)
  refine ⟨S, ?_, hC, ?_⟩
  · exact Finset.coe_subset.mp (by simp [S, Set.insert_subset_iff, a.prop, b.prop])
  have hle := matroidFinsetRank_le_card M S
  have hne : matroidFinsetRank M S ≠ S.card := fun h =>
    hnot ((matroidFinsetRank_eq_card_iff M S).mp h)
  have h1 := matroidFinsetRank_mono M {a.val} S (by simp [S])
  have hi : M.Indep (({a.val} : Finset α) : Set α) := by
    simpa only [Finset.coe_singleton] using parallelPairPartition_singleton_indep P a.prop
  have hsingle : matroidFinsetRank M {a.val} = 1 := by
    simpa only [Finset.card_singleton] using (matroidFinsetRank_eq_card_iff M {a.val}).2 hi
  rw [hsingle] at h1
  omega


/-- The circuit-size condition for a paving matroid. -/
def PavingCircuits {α : Type*} (M : Matroid α) : Prop :=
  ∀ C, M.IsCircuit C → M.eRank ≤ C.encard

private theorem pavingCircuits_restrict {α : Type*} {M : Matroid α} {R : Set α}
    (hP : PavingCircuits M) (hR : R ⊆ M.E) : PavingCircuits (M ↾ R) := by
  intro C hC
  rw [← (M ↾ R).eRk_ground, Matroid.restrict_ground_eq, M.restrict_eRk_eq Set.Subset.rfl]
  exact (M.eRk_le_eRank R).trans (hP C ((Matroid.restrict_isCircuit_iff hR).mp hC).1)

/-- Every minor of a finite paving matroid is paving. -/
theorem PavingCircuits.of_minor {α : Type*} [Fintype α] {M N : Matroid α}
    (hM : PavingCircuits M) (hNM : N ≤m M) : PavingCircuits N := by
  have contractIndep (I : Set α) (hI : M.Indep I) : PavingCircuits (M ／ I) := by
    obtain ⟨B, hB⟩ := (M ／ I).exists_isBase
    obtain ⟨hBI, hdisj⟩ := hI.contract_isBase_iff.mp hB
    have hr : M.eRank = (M ／ I).eRank + I.encard := by
      rw [← hBI.encard_eq_eRank, Set.encard_union_eq hdisj, hB.encard_eq_eRank]
    intro C hC
    obtain ⟨K, hK, _, hKC⟩ := hC.exists_subset_isCircuit_of_contract
    have hle := (hM K hK).trans ((Set.encard_le_encard hKC).trans (Set.encard_union_le C I))
    rw [hr] at hle
    exact (ENat.add_le_add_iff_right (Set.toFinite I).encard_lt_top.ne).mp hle
  obtain ⟨C, D, rfl⟩ := hNM
  obtain ⟨I, hI⟩ := M.exists_isBasis' C
  have hC : PavingCircuits (M ／ C) := by
    rw [hI.contract_eq_contract_delete, Matroid.delete_eq_restrict]
    exact pavingCircuits_restrict (contractIndep I hI.indep) Set.sdiff_subset
  rw [Matroid.delete_eq_restrict]
  exact pavingCircuits_restrict hC Set.sdiff_subset

private theorem pavingCircuits_reducedCore_of_uniformCore {α : Type*} [Fintype α]
    {M : Matroid α} (h : HasUniformCore M) : PavingCircuits (matroidReducedCore M) := by
  rw [matroidReducedCore_eq_ground_restrict]
  let R := (M.E \ M.loops) \ M.coloops
  let k := M.eRank.toNat - M.coloops.ncard
  change PavingCircuits (M ↾ R)
  have independent (I : Set α) (hI : I ⊆ R) : (M ↾ R).Indep I ↔ I.ncard ≤ k := by
    rw [Matroid.restrict_indep_iff, and_iff_left hI, h I, and_iff_right (hI.trans Set.sdiff_subset)]
    have he : I \ M.coloops = I := Set.sdiff_subset.antisymm
      (fun a ha => ⟨ha, (hI ha).2⟩)
    rw [he]
  intro C hC
  have hc : k < C.ncard := lt_of_not_ge (fun hle => hC.not_indep ((independent C hC.subset_ground).mpr hle))
  obtain ⟨B,hB⟩ := (M ↾ R).exists_isBase
  have hn := (independent B hB.subset_ground).mp hB.indep
  rw [← hB.encard_eq_eRank,
    ← Set.Finite.cast_ncard_eq (Set.toFinite B), ← Set.Finite.cast_ncard_eq (Set.toFinite C)]
  exact_mod_cast (hn.trans hc.le)

private theorem mixed_pair_coefficient_zero_of_paving {α : Type*} [Fintype α]
    (M : Matroid α) (hP : PavingCircuits M) (hR : 2 < M.eRank.toNat) :
    matroidTutteShiftedCoeff M (M.eRank.toNat - 1) 1 = 0 := by
  rw [matroidTutteShiftedCoeff_eq_card]
  have no_subset : (M.E.toFinset.powerset.filter fun S =>
      M.eRank.toNat - matroidFinsetRank M S = M.eRank.toNat - 1 ∧ S.card - matroidFinsetRank M S = 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S h
    obtain ⟨hs, hp, hq⟩ := Finset.mem_filter.mp h
    have hr : matroidFinsetRank M S = 1 := by omega
    have hc : S.card = 2 := by omega
    have hSE : (S : Set α) ⊆ M.E := by
      simpa using Finset.coe_subset.mpr (Finset.mem_powerset.mp hs)
    have hdep : M.Dep (S : Set α) := (M.not_indep_iff hSE).mp (fun hi => by
      have hh := (matroidFinsetRank_eq_card_iff M S).mpr hi
      omega)
    obtain ⟨C, hCS, hC⟩ := hdep.exists_isCircuit_subset
    have hh := (hP C hC).trans (Set.encard_mono hCS)
    rw [Set.encard_coe_eq_coe_finsetCard, hc] at hh
    have hfinite : M.eRank ≠ ⊤ := by
      simpa only [← M.eRk_ground] using (M.isRkFinite_of_finite (Set.toFinite M.E)).eRk_lt_top.ne
    rw [← ENat.natCast_toNat hfinite] at hh
    have : M.eRank.toNat ≤ 2 := by exact_mod_cast hh
    omega
  rw [no_subset, Finset.card_empty, Nat.cast_zero]

private theorem mixed_pair_coefficient_pos_of_parallelPairs {α : Type*} [Fintype α]
    (M : Matroid α) (P : ParallelPairPartition M) (hR : 0 < M.eRank.toNat) :
    0 < matroidTutteShiftedCoeff M (M.eRank.toNat - 1) 1 := by
  obtain ⟨S, hS, hC, hA⟩ := parallelPairPartition_has_rank_one_pair P hR
  rw [matroidTutteShiftedCoeff_eq_card, Int.natCast_pos, Finset.card_pos]
  exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, by simp [hA, hC]⟩⟩

private theorem parallelPairPartition_paving_of_tutte_eq_paving {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hM : PavingCircuits M) (P : ParallelPairPartition N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) : PavingCircuits N := by
  have hRank := matroidRank_eq_of_tutte_eq M N hT
  apply parallelPairPartition_paving_of_rank_le_two P
  by_contra! hR
  have h₀ := mixed_pair_coefficient_zero_of_paving M hM (hRank.symm ▸ hR)
  have h₁ := mixed_pair_coefficient_pos_of_parallelPairs N P (by omega)
  have hc : matroidTutteShiftedCoeff M (M.eRank.toNat - 1) 1 =
      matroidTutteShiftedCoeff N (N.eRank.toNat - 1) 1 := by
    simp only [matroidTutteShiftedCoeff, hRank, hT]
  omega

/-- A nontrivial connected uniform matroid has positive x-linear coefficient. -/
theorem finiteUniformMatroid_coeff_x_pos {α : Type*} [Fintype α]
    (E : Set α) (r : ℕ) (hr : 0 < r) (hE : r < E.ncard ∨ (r = 1 ∧ E.ncard = 1)) :
    0 < (matroidTuttePolynomial (finiteUniformMatroid r E)).coeff (Finsupp.single false 1) := by
  induction hn : E.ncard using Nat.strong_induction_on generalizing E r with
  | ind n ih =>
    let U := finiteUniformMatroid r E
    let x := Finsupp.single false 1
    have hne : E.Nonempty := (Set.ncard_pos (s := E)).mp (by omega)
    obtain ⟨e, he⟩ := hne
    let S := E \ {e}
    have hs : S.ncard = E.ncard - 1 :=
      (Set.ncard_sdiff (Set.singleton_subset_iff.mpr he)).trans (by rw [Set.ncard_singleton])
    have hsmall : S.ncard < n := by omega
    have hI : U.Indep ({e} : Set α) :=
      (finiteUniformMatroid_indep_iff r E {e}).mpr
        ⟨Set.singleton_subset_iff.mpr he, by simpa using (Nat.succ_le_iff.mpr hr)⟩
    have hnloop : ¬ U.IsLoop e := (hI.isNonloop_of_mem (Set.mem_singleton e)).not_isLoop
    rcases hE with hlt | ⟨rfl, hEq⟩
    · have hnotcol : ¬ U.IsColoop e := by
        obtain ⟨B, hBS, hB⟩ := Set.exists_subset_card_eq (show r ≤ S.ncard by omega)
        have hBase := finiteUniformMatroid_isBase_of_card r E B (hBS.trans Set.sdiff_subset) hB
        exact fun hc => (hBS (hc.mem_of_isBase hBase)).2 (Set.mem_singleton e)
      rw [matroidTuttePolynomial_delete_contraction U e he hnloop hnotcol, AddMonoidAlgebra.coeff_add]
      change 0 < (matroidTuttePolynomial (U ＼ {e})).coeff x + (matroidTuttePolynomial (U ／ {e})).coeff x
      by_cases h1 : r = 1
      · have hdel : U ＼ {e} = finiteUniformMatroid r S := by
          refine Matroid.ext_indep rfl fun I hIS => ?_
          change I ⊆ S at hIS
          have hD : Disjoint I ({e} : Set α) :=
            Set.disjoint_singleton_right.mpr (fun hi => (hIS hi).2 (Set.mem_singleton e))
          rw [Matroid.delete_indep_iff, finiteUniformMatroid_indep_iff, finiteUniformMatroid_indep_iff,
            and_iff_left hD, and_iff_right hIS, and_iff_right (hIS.trans Set.sdiff_subset)]
        have hpos := ih _ hsmall S r hr (by omega) rfl
        have hnon := matroidTuttePolynomial_coeff_nonneg (U ／ {e}) x
        rw [← hdel] at hpos
        exact add_pos_of_pos_of_nonneg hpos hnon
      · have hcon : U ／ {e} = finiteUniformMatroid (r - 1) S := by
          refine Matroid.ext_indep rfl fun I hIS => ?_
          change I ⊆ S at hIS
          have hnI : e ∉ I := fun hi => (hIS hi).2 (Set.mem_singleton e)
          have hD : Disjoint I ({e} : Set α) := Set.disjoint_singleton_right.mpr hnI
          rw [hI.contract_indep_iff, finiteUniformMatroid_indep_iff,
            finiteUniformMatroid_indep_iff, Set.ncard_union_eq hD, Set.ncard_singleton,
            and_iff_right hIS, and_iff_right hD,
            and_iff_right (Set.union_subset (hIS.trans Set.sdiff_subset) (Set.singleton_subset_iff.mpr he))]
          omega
        have hpos := ih _ hsmall S (r - 1) (by omega) (by omega) rfl
        have hnon := matroidTuttePolynomial_coeff_nonneg (U ＼ {e}) x
        rw [← hcon] at hpos
        exact add_pos_of_nonneg_of_pos hnon hpos
    · have hSingleton : E = {e} := (Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr he) (by simp [hEq])).symm
      have hColoop : U.IsColoop e := Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB => by
        obtain ⟨hsub, hcard⟩ := (finiteUniformMatroid_isBase_iff 1 E B (by omega)).mp hB
        have heq : B = E := Set.eq_of_subset_of_ncard_le hsub (by omega)
        exact heq.symm ▸ he
      have hcon : U ／ {e} = Matroid.emptyOn α := Matroid.ground_eq_empty_iff.mp
        (by rw [Matroid.contract_ground, finiteUniformMatroid_ground, hSingleton, Set.sdiff_self])
      rw [matroidTuttePolynomial_coloop U e hColoop, hcon]
      simp [MvPolynomial.coeff_X]

/-- The reduced core is nonempty exactly when the nonloops outnumber the rank. -/
theorem reducedCore_nonempty_iff {α : Type*} [Fintype α] (M : Matroid α) :
    (matroidReducedCore M).E.Nonempty ↔ M.eRank.toNat + M.loops.toFinset.card < M.E.toFinset.card := by
  let P := M.E \ M.loops
  have hP : P.ncard = M.E.toFinset.card - M.loops.toFinset.card := by
    simp [P, Set.ncard_sdiff M.loops_subset_ground, Set.ncard_eq_toFinset_card']
  have hM : (matroidReducedCore M).E = P \ M.coloops := by
    rw [matroidReducedCore_eq_ground_restrict, Matroid.restrict_ground_eq]
  have hCol : M.coloops ⊆ P := by
    intro x h
    have hc : M.IsColoop x := h
    exact ⟨hc.mem_ground, fun hl => (show M.IsLoop x from hl).not_isColoop hc⟩
  have hBase (B : Set α) (hB : M.IsBase B) : B ⊆ P ∧ B.ncard = M.eRank.toNat := by
    refine ⟨fun _ h => ⟨hB.subset_ground h, (hB.indep.isNonloop_of_mem h).not_isLoop⟩, ?_⟩
    rw [Set.ncard_def, hB.encard_eq_eRank]
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBR := hBase B hB
  have hle : M.eRank.toNat ≤ P.ncard := hBR.2 ▸ Set.ncard_le_ncard hBR.1
  have hLoops := Finset.card_le_card (Set.toFinset_subset_toFinset.mpr M.loops_subset_ground)
  rw [hM]
  constructor
  · intro h
    suffices hlt : M.eRank.toNat < P.ncard by omega
    by_contra hn
    have hEq : M.eRank.toNat = P.ncard := le_antisymm hle (not_lt.mp hn)
    obtain ⟨x, hx, hn⟩ := h
    apply hn
    exact Matroid.isColoop_iff_forall_mem_isBase.mpr fun A hA => by
      have ha := hBase A hA
      rwa [Set.eq_of_subset_of_ncard_le ha.1 (by rw [ha.2, hEq])]
  · intro h
    have hlt : M.eRank.toNat < P.ncard := by omega
    by_contra hn
    have he : P = M.coloops := ((Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hn))).antisymm hCol
    have hsub : M.coloops ⊆ B := fun _ h => (show M.IsColoop _ from h).mem_of_isBase hB
    rw [he] at hlt
    exact (not_lt_of_ge ((Set.ncard_le_ncard hsub).trans_eq hBR.2)) hlt

private theorem uniformReducedCore_coeff_x_pos {α : Type*} [Fintype α]
    (M : Matroid α) (hM : HasUniformCore M) (hne : (matroidReducedCore M).E.Nonempty) :
    0 < (matroidTuttePolynomial (matroidReducedCore M)).coeff (Finsupp.single false 1) := by
  let N := matroidReducedCore M
  let r := N.eRank.toNat
  have hU : N = finiteUniformMatroid r N.E := by
    refine Matroid.ext_indep (M₁ := N) (M₂ := finiteUniformMatroid r N.E) rfl fun I hI => ?_
    exact ((hasUniformCore_iff_reducedCore_uniform M).mp hM I).trans
      (finiteUniformMatroid_indep_iff r N.E I).symm
  obtain ⟨a, ha⟩ := hne
  have hNonloop := matroidReducedCore_isNonloop M ha
  have hRank : 0 < r := by
    have h := matroidFinsetRank_le_rank N {a}
    rw [matroidFinsetRank_singleton_of_isNonloop N a hNonloop] at h
    exact h
  have hGroundRank : r ≤ N.E.ncard := by
    obtain ⟨B, hB⟩ := N.exists_isBase
    have h : B.ncard = r := by rw [Set.ncard_def, hB.encard_eq_eRank]
    exact h ▸ Set.ncard_le_ncard hB.subset_ground
  have hlt : r < N.E.ncard := by
    by_contra hn
    have he := le_antisymm hGroundRank (not_lt.mp hn)
    have hcol : N.IsColoop a := Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB => by
      have h : B.ncard = r := by rw [Set.ncard_def, hB.encard_eq_eRank]
      rwa [Set.eq_of_subset_of_ncard_le hB.subset_ground (by rw [h, he])]
    have hc := (matroidReducedCore_cyclic_ground M) a ha
    obtain ⟨C, _, hC, hCa⟩ := hc
    exact hcol.notMem_isCircuit hC hCa
  change 0 < (matroidTuttePolynomial N).coeff _
  rw [hU]
  exact finiteUniformMatroid_coeff_x_pos _ _ hRank (Or.inl hlt)

/-- The two exponents used to order a class by its first Tutte coefficient. -/
def reducedCoreTutteKey {α : Type*} [Fintype α] (M : Matroid α) : ℕ × ℕ :=
  (M.loops.toFinset.card, M.coloops.toFinset.card +
    if (matroidReducedCore M).E.Nonempty then 1 else 0)

/-- Translate exponents in the order (y, x) to a multivariate monomial. -/
def tutteExponent (a : ℕ × ℕ) : Bool →₀ ℕ :=
  Finsupp.single true a.1 + Finsupp.single false a.2

/-- A nonzero x-linear coefficient of the nonempty core gives the first
coefficient in the lexicographic order on the y and x exponents. -/
theorem reducedCoreTutteKey_coeff {α : Type*} [Fintype α] (M : Matroid α)
    (hx : (matroidReducedCore M).E.Nonempty →
      (matroidTuttePolynomial (matroidReducedCore M)).coeff (Finsupp.single false 1) ≠ 0) :
    (matroidTuttePolynomial M).coeff (tutteExponent (reducedCoreTutteKey M)) ≠ 0 ∧
    ∀ a, a.1 < (reducedCoreTutteKey M).1 ∨
      a.1 = (reducedCoreTutteKey M).1 ∧ a.2 < (reducedCoreTutteKey M).2 →
        (matroidTuttePolynomial M).coeff (tutteExponent a) = 0 := by
  let l := M.loops.toFinset.card
  let c := M.coloops.toFinset.card
  let N := matroidReducedCore M
  have factor : matroidTuttePolynomial M =
      MvPolynomial.monomial (tutteExponent (l, c)) 1 * matroidTuttePolynomial N := by
    rw [matroidTuttePolynomial_core_factor, ← mul_assoc, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rfl
  have hCoeff (b : ℕ × ℕ) :
      (matroidTuttePolynomial M).coeff (tutteExponent b) =
        if l ≤ b.1 ∧ c ≤ b.2 then (matroidTuttePolynomial N).coeff
          (tutteExponent (b.1 - l, b.2 - c)) else 0 := by
    rw [factor, MvPolynomial.coeff_monomial_mul', one_mul]
    have hle : tutteExponent (l, c) ≤ tutteExponent b ↔ l ≤ b.1 ∧ c ≤ b.2 := by
      simp only [Finsupp.le_def]
      exact ⟨fun h => ⟨by simpa [tutteExponent] using h true, by simpa [tutteExponent] using h false⟩,
        fun h x => by cases x <;> simp [tutteExponent, h.1, h.2]⟩
    have hsub : tutteExponent b - tutteExponent (l, c) = tutteExponent (b.1 - l, b.2 - c) := by
      ext k
      cases k <;> simp [tutteExponent]
    by_cases h : l ≤ b.1 ∧ c ≤ b.2
    · rw [ite_eq_left (hle.mpr h), ite_eq_left h, hsub]
    · rw [ite_eq_right (h ∘ hle.mp), ite_eq_right h]
  by_cases hn : N.E.Nonempty
  · have hkey : reducedCoreTutteKey M = (l, c + 1) := by simp [reducedCoreTutteKey, hn, N, l, c]
    rw [hkey]
    refine ⟨?_, ?_⟩
    · rw [hCoeff]
      simpa [tutteExponent] using hx hn
    · intro a ha
      rw [hCoeff]
      rcases ha with hl | ⟨hl, hc⟩
      · simp [(not_le_of_gt hl)]
      · by_cases h : c ≤ a.2
        · have hz : a.2 = c := by omega
          simp [hl, hz, tutteExponent, matroidTuttePolynomial_constantCoeff_of_nonempty N hn]
        · simp [h]
  · have hkey : reducedCoreTutteKey M = (l, c) := by simp [reducedCoreTutteKey, hn, N, l, c]
    have hEmpty : N = Matroid.emptyOn α :=
      Matroid.ground_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hn)
    rw [hkey]
    refine ⟨?_, ?_⟩
    · rw [hCoeff]
      simp [hEmpty, tutteExponent]
    · intro a ha
      rw [hCoeff]
      rcases ha with hl | ⟨hl, hc⟩
      · simp [not_le_of_gt hl]
      · simp [not_le_of_gt hc]

/-- A structural family containing the sparse paving and partition families
from Ferroni–Schröter, arXiv:2403.17696, Lemmas 4.4 and 4.5. The partition cases are the uniform
cores and direct sums of rank-one pairs, with loops and coloops allowed. -/
def HasPavingOrPairCore {α : Type*} (M : Matroid α) : Prop :=
  PavingCircuits (matroidReducedCore M) ∨ Nonempty (ParallelPairPartition (matroidReducedCore M))

theorem hasPavingOrPairCore_of_paving {α : Type*} {M : Matroid α}
    (h : ∀ C, M.IsCircuit C → M.eRank ≤ C.encard) : HasPavingOrPairCore M := by
  apply Or.inl
  rw [matroidReducedCore_eq_ground_restrict]
  exact pavingCircuits_restrict h (Set.sdiff_subset.trans Set.sdiff_subset)

theorem hasPavingOrPairCore_of_uniformCore {α : Type*} [Fintype α] {M : Matroid α}
    (h : HasUniformCore M) : HasPavingOrPairCore M :=
  Or.inl (pavingCircuits_reducedCore_of_uniformCore h)

/-- The ordinary Tutte polynomial determines the nullity-one profile, circuit
polynomial, and sphere count for paving cores and parallel-pair cores. -/
theorem matroidPavingOrPairCore_invariants_eq_of_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β)
    (hM : HasPavingOrPairCore M) (hN : HasPavingOrPairCore N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  have hCore := matroidReducedCore_tutte_eq_of_tutte_eq M N hT
  have paving (p : PavingCircuits (matroidReducedCore M)) (q : PavingCircuits (matroidReducedCore N)) :=
    matroidReducedCoreAntichain_invariants_eq_of_tutte_eq M N
      (properCyclicFlatsAntichain_of_paving _ p) (properCyclicFlatsAntichain_of_paving _ q) hT
  rcases hM with p | hP
  · rcases hN with q | hQ
    · exact paving p q
    · obtain ⟨Q⟩ := hQ
      exact paving p (parallelPairPartition_paving_of_tutte_eq_paving _ _ p Q hCore)
  · obtain ⟨P⟩ := hP
    rcases hN with q | hQ
    · exact paving (parallelPairPartition_paving_of_tutte_eq_paving _ _ q P hCore.symm) q
    · obtain ⟨Q⟩ := hQ
      exact matroidReducedCore_invariants_eq_of_configIso M N
        (parallelPairPartition_groundIso_of_tutte_eq _ _ P Q hCore).cyclicFlatConfigIso hT

/-- The four structural hypotheses used for ordinary Tutte sufficiency. -/
inductive TutteComponentClass
  | cyclicFlatAntichain
  | uniformCore
  | oneProperCyclicFlatCore
  | pavingOrPairCore

def TutteComponentClass.Holds (C : TutteComponentClass) (M : FiniteMatroidComponent.{0}) : Prop :=
  match C with
  | .cyclicFlatAntichain => ProperCyclicFlatsAntichain M.matroid
  | .uniformCore => HasUniformCore M.matroid
  | .oneProperCyclicFlatCore => HasAtMostOneProperCyclicFlat (matroidReducedCore M.matroid)
  | .pavingOrPairCore => HasPavingOrPairCore M.matroid

/-- Ordinary Tutte sufficiency for each of the four classes extends to
finite sums of nonempty connected matroids in that class. -/
theorem MatroidDirectSum.class_invariants_eq_of_connected_tutte_eq
    (C : TutteComponentClass) (D E : MatroidDirectSum.{0})
    (hD : ∀ M ∈ D.components, MatroidRankConnected M.matroid ∧ M.matroid.E.Nonempty ∧ C.Holds M)
    (hE : ∀ N ∈ E.components, MatroidRankConnected N.matroid ∧ N.matroid.E.Nonempty ∧ C.Holds N)
    (hT : matroidTuttePolynomial D.matroid = matroidTuttePolynomial E.matroid) :
    finiteMatroidNullityOneProfile D.matroid = finiteMatroidNullityOneProfile E.matroid ∧
      finiteMatroidCircuitPolynomial D.matroid = finiteMatroidCircuitPolynomial E.matroid ∧
      finiteMatroidSphereCount D.matroid = finiteMatroidSphereCount E.matroid := by
  let dOrder := Fintype.equivFin D.groundType
  let eOrder := Fintype.equivFin E.groundType
  let : LinearOrder D.groundType := LinearOrder.lift' dOrder dOrder.injective
  let : LinearOrder E.groundType := LinearOrder.lift' eOrder eOrder.injective
  simp only [finiteMatroidNullityOneProfile_eq_ambient, finiteMatroidCircuitPolynomial_eq_ambient,
    finiteMatroidSphereCount_eq_explicit]
  apply profile_circuit_sphereCount_eq_of_tutte_eq_of_connected D E
    (fun M hM => ⟨(hD M hM).1, (hD M hM).2.1⟩)
    (fun N hN => ⟨(hE N hN).1, (hE N hN).2.1⟩) _ hT
  intro M hM N hN h
  have hMC := (hD M hM).2.2
  have hNC := (hE N hN).2.2
  rw [← finiteMatroidNullityOneProfile_eq_ambient, ← finiteMatroidNullityOneProfile_eq_ambient]
  cases C with
  | cyclicFlatAntichain =>
    exact (matroidCyclicFlatAntichain_invariants_eq_of_tutte_eq M.matroid N.matroid hMC hNC h).1
  | uniformCore =>
    exact (matroidUniformCore_invariants_eq_of_tutte_eq M.matroid N.matroid hMC hNC h).1
  | oneProperCyclicFlatCore =>
    exact (matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq M.matroid N.matroid hMC hNC h).1
  | pavingOrPairCore =>
    exact (matroidPavingOrPairCore_invariants_eq_of_tutte_eq M.matroid N.matroid hMC hNC h).1

private theorem tutte_eq_of_groundIso {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (i : MatroidGroundIso M N) :
    matroidTuttePolynomial M = matroidTuttePolynomial N := by
  have h := i.finiteMatroidGInvariant_eq
  rw [finiteMatroidGInvariant_eq_ambient, finiteMatroidGInvariant_eq_ambient] at h
  rw [← matroidChainTutte_one_rename, ← matroidChainTutte_one_rename,
    matroidChainTutte_eq_of_GInvariant_eq M N h 1]

/-- A signed Tutte relation preserves G-vectors if the first coefficient
determines the G-vector on the given family. -/
theorem matroidGInvariant_sum_eq_zero_of_reducedCoreTutteKey {α ι : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α)
    (hx : ∀ i ∈ s, (matroidReducedCore (M i)).E.Nonempty →
      (matroidTuttePolynomial (matroidReducedCore (M i))).coeff (Finsupp.single false 1) ≠ 0)
    (hG : ∀ i j, i ∈ s → j ∈ s → reducedCoreTutteKey (M i) = reducedCoreTutteKey (M j) →
      matroidGInvariant (M i) = matroidGInvariant (M j))
    (hT : ∑ i ∈ s, w i • matroidTuttePolynomial (M i) = 0)
    (p : List ℕ) : ∑ i ∈ s, w i * (matroidGInvariant (M i) p : ℤ) = 0 := by
  let key (i : ι) := reducedCoreTutteKey (M i)
  let keys := s.image key
  let weight (a : ℕ × ℕ) := ∑ i ∈ s.filter (fun i => key i = a), w i
  have hTutte (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (he : key i = key j) :
      matroidTuttePolynomial (M i) = matroidTuttePolynomial (M j) := by
    rw [← matroidChainTutte_one_rename, ← matroidChainTutte_one_rename,
      matroidChainTutte_eq_of_GInvariant_eq (M i) (M j) (hG i j hi hj he) 1]
  have hFiber (a : ℕ × ℕ) (g : ι → ℤ) (j : ι) (hj : j ∈ s) (hja : key j = a)
      (hg : ∀ i ∈ s, key i = key j → g i = g j) :
      ∑ i ∈ s.filter (fun i => key i = a), w i * g i = weight a * g j := by
    change _ = (∑ i ∈ s.filter (fun i => key i = a), w i) * g j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hia⟩ := Finset.mem_filter.mp hi
    rw [hg i hi (hia.trans hja.symm)]
  have hZero : ∀ a ∈ keys, weight a = 0 := by
    intro b hb
    by_contra hW
    let nz := keys.filter fun a => weight a ≠ 0
    obtain ⟨base, hb, hBase⟩ := Finset.exists_min_image nz Prod.fst
      ⟨b, Finset.mem_filter.mpr ⟨hb, hW⟩⟩
    let same := nz.filter fun a => a.1 = base.1
    obtain ⟨a, ha, hA⟩ := Finset.exists_min_image same Prod.snd
      ⟨base, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    obtain ⟨haNZ, haBase⟩ := Finset.mem_filter.mp ha
    obtain ⟨haK, haW⟩ := Finset.mem_filter.mp haNZ
    obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp haK
    let g (i : ι) := (matroidTuttePolynomial (M i)).coeff (tutteExponent a)
    have hCoeff : ∑ i ∈ s, w i * g i = 0 := by
      have h := congrArg (MvPolynomial.lcoeff (R := ℤ) (tutteExponent a)) hT
      simp only [map_sum, map_zsmul, map_zero] at h
      change (∑ i ∈ s, w i • g i) = 0 at h
      simpa only [zsmul_eq_mul, Int.cast_id] using h
    rw [← Finset.sum_fiberwise_of_maps_to (t := keys)
      (fun i hi => Finset.mem_image_of_mem key hi) (fun i => w i * g i),
      Finset.sum_eq_single_of_mem a haK] at hCoeff
    · have hjne : g j ≠ 0 := by
        dsimp [g]
        rw [← hja]
        exact (reducedCoreTutteKey_coeff (M j) (hx j hj)).1
      rw [hFiber a g j hj hja (fun i hi he =>
        congrArg (fun P : MvPolynomial Bool ℤ => P.coeff (tutteExponent a))
          (hTutte i j hi hj he))] at hCoeff
      exact haW ((mul_eq_zero.mp hCoeff).resolve_right hjne)
    · intro c hc hca
      obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp hc
      rw [hFiber c g i hi hic (fun k hk he =>
        congrArg (fun P : MvPolynomial Bool ℤ => P.coeff (tutteExponent a))
          (hTutte k i hk hi he))]
      by_cases hw : weight c = 0
      · rw [hw, zero_mul]
      · have hcNZ : c ∈ nz := Finset.mem_filter.mpr ⟨hc, hw⟩
        have hle := hBase c hcNZ
        have hBefore : a.1 < c.1 ∨ a.1 = c.1 ∧ a.2 < c.2 := by
          by_cases h : a.1 < c.1
          · exact Or.inl h
          · have he : a.1 = c.1 := by omega
            have hd := hA c (Finset.mem_filter.mpr ⟨hcNZ, he.symm.trans haBase⟩)
            exact Or.inr ⟨he, lt_of_le_of_ne hd fun h => hca (Prod.ext he.symm h.symm)⟩
        have hg : g i = 0 := by
          apply (reducedCoreTutteKey_coeff (M i) (hx i hi)).2
          change a.1 < (key i).1 ∨ a.1 = (key i).1 ∧ a.2 < (key i).2
          rwa [hic]
        rw [hg, mul_zero]
  let g (i : ι) := (matroidGInvariant (M i) p : ℤ)
  change ∑ i ∈ s, w i * g i = 0
  rw [← Finset.sum_fiberwise_of_maps_to (t := keys)
    (fun i hi => Finset.mem_image_of_mem key hi) (fun i => w i * g i)]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ha
  rw [hFiber a g j hj hja (fun i hi he => by
    simp [g, hG i j hi hj he]), hZero a ha, zero_mul]

/-- The ordinary Tutte polynomial is valuatively universal over the
rationals for matroids with a uniform core and arbitrary loops and coloops. -/
theorem matroidUniformCore_tutte_universal {α : Type*} [Fintype α] (r : ℕ)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      HasUniformCore M → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M := by
  refine matroidTutte_universal_on_of_integer_GInvariant_relations r HasUniformCore ?_ f hval hinv
  intro ι s w M hC hE hr hT p
  let key (i : ι) := reducedCoreTutteKey (M i)
  have hIso (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (he : key i = key j) :
      matroidGInvariant (M i) = matroidGInvariant (M j) := by
    have hc : (M i).E.toFinset.card = (M j).E.toFinset.card := by rw [hE i hi, hE j hj]
    have hl := congrArg Prod.fst he
    have hcol := congrArg Prod.snd he
    change (M i).loops.toFinset.card = (M j).loops.toFinset.card at hl
    have hNonempty : (matroidReducedCore (M i)).E.Nonempty ↔ (matroidReducedCore (M j)).E.Nonempty := by
      rw [reducedCore_nonempty_iff, reducedCore_nonempty_iff, hl, hr i hi, hr j hj, hc]
    change (M i).coloops.toFinset.card + (if (matroidReducedCore (M i)).E.Nonempty then 1 else 0) =
      (M j).coloops.toFinset.card + (if (matroidReducedCore (M j)).E.Nonempty then 1 else 0) at hcol
    rw [hNonempty] at hcol
    have h := (matroidUniformCore_groundIso_of_cards_eq _ _ (hC i hi) (hC j hj)
      hc ((hr i hi).trans (hr j hj).symm) hl (Nat.add_right_cancel hcol)).finiteMatroidGInvariant_eq
    simpa only [finiteMatroidGInvariant_eq_ambient] using h
  exact matroidGInvariant_sum_eq_zero_of_reducedCoreTutteKey s w M
    (fun i hi hn => (uniformReducedCore_coeff_x_pos (M i) (hC i hi) hn).ne')
    hIso hT p

/-- Ordinary Tutte sufficiency for matroids presented by their connected
components up to relabeling of their grounds. -/
theorem matroid_invariants_eq_of_connected_component_tutte_eq {α β : Type}
    [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β}
    (C : TutteComponentClass) (D E : MatroidDirectSum.{0})
    (i : MatroidGroundIso M D.matroid) (j : MatroidGroundIso N E.matroid)
    (hD : ∀ K ∈ D.components, MatroidRankConnected K.matroid ∧ K.matroid.E.Nonempty ∧ C.Holds K)
    (hE : ∀ K ∈ E.components, MatroidRankConnected K.matroid ∧ K.matroid.E.Nonempty ∧ C.Holds K)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  have h := (tutte_eq_of_groundIso i).symm.trans (hT.trans (tutte_eq_of_groundIso j))
  obtain ⟨hΞ, hR, hb⟩ := D.class_invariants_eq_of_connected_tutte_eq C E hD hE h
  exact ⟨i.finiteMatroidNullityOneProfile_eq.trans (hΞ.trans j.finiteMatroidNullityOneProfile_eq.symm),
    i.finiteMatroidCircuitPolynomial_eq.trans (hR.trans j.finiteMatroidCircuitPolynomial_eq.symm),
    i.finiteMatroidSphereCount_eq.trans (hb.trans j.finiteMatroidSphereCount_eq.symm)⟩

end
end DaisyRips
