/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ConnectedComponents
import DaisyRips.Matroid.ExcludedMinorTutte
import DaisyRips.Matroid.GraphicSchubertTutte

open Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The direct sum of three copies of the rank-one matroid on three elements. -/
def matroidThreeParallelTriples : Matroid (Fin 3 × Fin 3) :=
  Matroid.sum' (fun _ : Fin 3 => finiteUniformMatroid 1 (univ : Set (Fin 3)))

private theorem tripleSum_ground : matroidThreeParallelTriples.E = univ := by
  rw [matroidThreeParallelTriples, Matroid.sum'_ground_eq]
  ext ⟨i, j⟩
  simp

private theorem tripleSum_indep {I : Set (Fin 3 × Fin 3)} :
    matroidThreeParallelTriples.Indep I ↔ ∀ i : Fin 3, (Prod.mk i ⁻¹' I).Subsingleton := by
  simp [matroidThreeParallelTriples, Matroid.sum'_indep_iff, Set.ncard_le_one_iff_subsingleton]

private theorem tripleSum_indep_singleton (x : Fin 3 × Fin 3) :
    matroidThreeParallelTriples.Indep {x} := by
  rw [tripleSum_indep]
  intro i j hj k hk
  exact congrArg Prod.snd ((Set.mem_singleton_iff.mp hj).trans (Set.mem_singleton_iff.mp hk).symm)

private theorem tripleSum_isCircuit_pair (i j k : Fin 3) (hne : j ≠ k) :
    matroidThreeParallelTriples.IsCircuit {(i, j), (i, k)} := by
  rw [Matroid.isCircuit_iff_forall_ssubset]
  refine ⟨⟨?_, by rw [tripleSum_ground]; exact Set.subset_univ _⟩, ?_⟩
  · intro h
    exact hne ((tripleSum_indep.mp h i) (by simp) (by simp))
  intro I hI
  have hn : (I.ncard : ℕ) < ({(i, j), (i, k)} : Set (Fin 3 × Fin 3)).ncard :=
    Set.ncard_lt_ncard hI
  rw [Set.ncard_pair (by simpa using hne)] at hn
  have hcard : I.ncard ≤ 1 := by omega
  rcases (Set.ncard_le_one_iff_eq (Set.toFinite I)).mp hcard with rfl | ⟨x, rfl⟩
  · exact matroidThreeParallelTriples.empty_indep
  · exact tripleSum_indep_singleton x

private theorem tripleSum_circuit {C : Set (Fin 3 × Fin 3)}
    (hc : matroidThreeParallelTriples.IsCircuit C) :
    ∃ i j k : Fin 3, j ≠ k ∧ C = {(i, j), (i, k)} := by
  have h := hc.not_indep
  rw [tripleSum_indep] at h
  push Not at h
  obtain ⟨i, j, hj, k, hk, hne⟩ := h
  have hsub : ({(i, j), (i, k)} : Set (Fin 3 × Fin 3)) ⊆ C :=
    Set.insert_subset hj (Set.singleton_subset_iff.mpr hk)
  exact ⟨i, j, k, hne, (hc.eq_of_dep_subset (tripleSum_isCircuit_pair i j k hne).dep hsub).symm⟩

/-- The ground set of one uniform summand of the three-triple example. -/
def tripleBlock (i : Fin 3) : Set (Fin 3 × Fin 3) := {x | x.1 = i}

/-- Restriction to one summand is the rank-one uniform matroid on that triple. -/
theorem matroidThreeParallelTriples_restrict_block (i : Fin 3) :
    matroidThreeParallelTriples ↾ tripleBlock i = finiteUniformMatroid 1 (tripleBlock i) := by
  refine Matroid.ext_indep (show (matroidThreeParallelTriples ↾ tripleBlock i).E =
    (finiteUniformMatroid 1 (tripleBlock i)).E from rfl) ?_
  intro I hI
  change I ⊆ tripleBlock i at hI
  rw [Matroid.restrict_indep_iff, and_iff_left hI, finiteUniformMatroid_indep_iff,
    and_iff_right hI, tripleSum_indep, Set.ncard_le_one_iff_subsingleton]
  constructor
  · intro h x hx y hy
    have hx' : x.1 = i := hI hx
    have hy' : y.1 = i := hI hy
    refine Prod.ext (hx'.trans hy'.symm) (h i ?_ ?_)
    · change (i, x.2) ∈ I
      rwa [← hx']
    · change (i, y.2) ∈ I
      rwa [← hy']
  · intro h j x hx y hy
    exact congrArg Prod.snd (h hx hy)

/-- Every triple is rank-connected. -/
theorem matroidThreeParallelTriples_block_rankConnected (i : Fin 3) :
    MatroidRankConnected (matroidThreeParallelTriples ↾ tripleBlock i) := by
  rw [matroidThreeParallelTriples_restrict_block i]
  let N := finiteUniformMatroid 1 (tripleBlock i)
  have hr : N.eRank = 1 :=
    finiteUniformMatroid_eRank 1 (tripleBlock i)
      ((show (tripleBlock i).Nonempty from ⟨(i,0), rfl⟩).ncard_pos)
  intro X Y _ hXY hX hY
  have hground : (X : Set _) ∪ (Y : Set _) = N.E := by
    simpa only [Finset.coe_union, Set.coe_toFinset] using
      congrArg (fun S : Finset (Fin 3 × Fin 3) => (S : Set (Fin 3 × Fin 3))) hXY
  have one (S : Finset (Fin 3 × Fin 3)) (hs : S.Nonempty) (hSE : (S : Set _) ⊆ N.E) :
      1 ≤ matroidFinsetRank N S := by
    obtain ⟨x, hx⟩ := hs
    have hi : N.Indep {x} := (finiteUniformMatroid_indep_iff _ _ _).mpr
      ⟨Set.singleton_subset_iff.mpr (hSE hx), by simp⟩
    have hmono := N.eRk_mono (Set.singleton_subset_iff.mpr (show x ∈ (S : Set _) from hx))
    rw [hi.eRk_eq_encard, Set.encard_singleton] at hmono
    exact ENat.toNat_le_toNat hmono (N.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne
  have hx := one X hX (fun x hx => by
    rw [← hground]
    exact Or.inl hx)
  have hy := one Y hY (fun x hx => by
    rw [← hground]
    exact Or.inr hx)
  change N.eRank.toNat < matroidFinsetRank N X + matroidFinsetRank N Y
  simp only [hr, ENat.toNat_one]
  omega

private theorem tripleSum_cyclicFlat (S : Set (Fin 3)) :
    matroidIsCyclicFlat matroidThreeParallelTriples (Prod.fst ⁻¹' S) := by
  constructor
  · rw [Matroid.isFlat_iff_closure_eq]
    apply Set.Subset.antisymm ?_ (matroidThreeParallelTriples.subset_closure _ (by
      rw [tripleSum_ground]; exact Set.subset_univ _))
    intro x hcl
    by_contra hx
    obtain ⟨C, hC, hc, hxC⟩ := (Matroid.mem_closure_iff_exists_isCircuit hx).mp hcl
    obtain ⟨i, j, k, hjk, rfl⟩ := tripleSum_circuit hc
    rcases hxC with he | he
    · have hnot : (i, k) ≠ x := fun h => hjk (congrArg Prod.snd (h.trans he).symm)
      have hy := hC (show (i, k) ∈ ({(i, j), (i, k)} : Set (Fin 3 × Fin 3)) by simp)
      have hy' : i ∈ S := hy.resolve_left hnot
      apply hx
      rw [he]
      exact hy'
    · have he' : x = (i, k) := Set.mem_singleton_iff.mp he
      have hnot : (i, j) ≠ x := fun h => hjk (congrArg Prod.snd (h.trans he'))
      have hy := hC (show (i, j) ∈ ({(i, j), (i, k)} : Set (Fin 3 × Fin 3)) by simp)
      have hy' : i ∈ S := hy.resolve_left hnot
      apply hx
      rw [he']
      exact hy'
  · rintro ⟨i, j⟩ hj
    obtain ⟨k, hk⟩ := exists_ne j
    exact ⟨{(i, j), (i, k)}, Set.insert_subset hj (Set.singleton_subset_iff.mpr hj),
      tripleSum_isCircuit_pair i j k hk.symm, by simp⟩

private theorem tripleBlock_not_forbidden (i : Fin 3) :
    ¬ HasLoopParallelPairColoopMinor (matroidThreeParallelTriples ↾ tripleBlock i) := by
  rintro ⟨N, l, p, q, c, hN, hpq, _, _, hpair, hc⟩
  have hps : ({p} : Set (Fin 3 × Fin 3)) ⊂ {p,q} := by
    refine (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)).ssubset_of_ne ?_
    intro he
    have hq : q ∈ ({p} : Set (Fin 3 × Fin 3)) := by rw [he]; simp
    exact hpq (Set.mem_singleton_iff.mp hq).symm
  have hp := hpair.ssubset_indep hps
  have hpc : ({c, p} : Set (Fin 3 × Fin 3)) ⊆ tripleBlock i := by
    have := (hc.insert_indep_of_indep hp).of_isMinor hN
    exact (Matroid.restrict_indep_iff.mp this).2
  have hI := (Matroid.restrict_indep_iff.mp ((hc.insert_indep_of_indep hp).of_isMinor hN)).1
  have hci : c.1 = i := hpc (by simp)
  have hpi : p.1 = i := hpc (by simp)
  have he : c.2 = p.2 := tripleSum_indep.mp hI i (by
    change (i, c.2) ∈ ({c, p} : Set (Fin 3 × Fin 3))
    simp [← hci]) (by
    change (i, p.2) ∈ ({c, p} : Set (Fin 3 × Fin 3))
    simp [← hpi])
  have hcp : c = p := Prod.ext (hci.trans hpi.symm) he
  exact hc.notMem_isCircuit hpair (by simp [hcp])

private theorem tripleSum_not_uniform : ¬ HasUniformCore matroidThreeParallelTriples := by
  let M := matroidThreeParallelTriples
  intro h
  have hl : M.loops = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change M.IsLoop x at hx
    exact hx.not_isNonloop ((tripleSum_indep_singleton x).isNonloop_of_mem (by simp))
  have hc : M.coloops = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i, j⟩ hj
    change M.IsColoop (i, j) at hj
    obtain ⟨k, hk⟩ := exists_ne j
    exact hj.notMem_isCircuit (tripleSum_isCircuit_pair i j k hk.symm) (by simp)
  have hi : M.Indep ({(0, 0), (1, 0)} : Set (Fin 3 × Fin 3)) := by
    rw [tripleSum_indep]
    intro i j hj k hk
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hj hk
    exact (hj.elim And.right And.right).trans (hk.elim And.right And.right).symm
  have hr : 2 ≤ M.eRank.toNat := by
    have hn := ENat.toNat_le_toNat hi.encard_le_eRank ((M.eRank_ne_top_iff).mpr inferInstance)
    simpa [Set.encard_pair (by decide : ((0, 0) : Fin 3 × Fin 3) ≠ (1, 0))] using hn
  have hbad : M.Indep ({(0, 0), (0, 1)} : Set (Fin 3 × Fin 3)) := by
    apply (h _).mpr
    rw [hl, hc]
    refine ⟨by simp [tripleSum_ground], ?_⟩
    simpa [Set.ncard_pair (by decide : ((0, 0) : Fin 3 × Fin 3) ≠ (0, 1))] using hr
  exact (tripleSum_isCircuit_pair 0 0 1 (by decide)).not_indep hbad

theorem matroidThreeParallelTriples_hasColoopParallelTripleMinor :
    HasColoopParallelTripleMinor matroidThreeParallelTriples := by
  let c : Fin 3 × Fin 3 := (1, 0)
  let C := tripleBlock 0
  let R := insert c C
  let M := matroidThreeParallelTriples
  let N := M ↾ R
  have hR : R ⊆ M.E := by rw [show M.E = univ from tripleSum_ground]; exact Set.subset_univ _
  have hcC : c ∉ C := by change (1 : Fin 3) ≠ 0; decide
  have hc : N.IsColoop c := by
    apply (Matroid.isColoop_iff_forall_notMem_isCircuit (show c ∈ N.E from Set.mem_insert _ _)).mpr
    intro K hK hcK
    obtain ⟨i, j, k, hjk, rfl⟩ := tripleSum_circuit ((Matroid.restrict_isCircuit_iff hR).mp hK).1
    have hKR := (Matroid.restrict_isCircuit_iff hR).mp hK |>.2
    have hi : i = 1 := by
      have he := hcK
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, c] at he
      exact (he.elim And.left And.left).symm
    have hj : (i, j) = c := by
      have h := hKR (by simp : (i, j) ∈ ({(i, j), (i, k)} : Set (Fin 3 × Fin 3)))
      exact h.resolve_right (by simp [C, tripleBlock, hi])
    have hk : (i, k) = c := by
      have h := hKR (by simp : (i, k) ∈ ({(i, j), (i, k)} : Set (Fin 3 × Fin 3)))
      exact h.resolve_right (by simp [C, tripleBlock, hi])
    exact hjk (congrArg Prod.snd (hj.trans hk.symm))
  have basis (x : Fin 3 × Fin 3) (hx : x ∈ C) : N.IsBase {x, c} := by
    have hx0 : x.1 = 0 := hx
    have hxc : x.1 ≠ c.1 := by rw [hx0]; decide
    have hi : M.Indep {x, c} := by
      apply tripleSum_indep.mpr
      intro i j hj k hk
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hj hk
      rcases hj with hj | hj <;> rcases hk with hk | hk
      · exact congrArg Prod.snd (hj.trans hk.symm)
      · have hj' : i = x.1 := congrArg Prod.fst hj
        have hk' : i = c.1 := congrArg Prod.fst hk
        exact False.elim (hxc (hj'.symm.trans hk'))
      · have hj' : i = c.1 := congrArg Prod.fst hj
        have hk' : i = x.1 := congrArg Prod.fst hk
        exact False.elim (hxc (hk'.symm.trans hj'))
      · exact congrArg Prod.snd (hj.trans hk.symm)
    apply ((Matroid.restrict_indep_iff).mpr ⟨hi, Set.insert_subset (Or.inr hx) (by simp [R])⟩).isBase_of_maximal
    intro J hJ hXJ
    apply hXJ.antisymm
    intro y hy
    rcases (hJ.subset_ground hy : y ∈ insert c C) with rfl | hyC
    · simp
    · left
      have hxJ := hXJ (by simp : x ∈ ({x,c} : Set (Fin 3 × Fin 3)))
      have hy0 : y.1 = 0 := hyC
      exact Prod.ext (hy0.trans hx0.symm) (tripleSum_indep.mp (Matroid.restrict_indep_iff.mp hJ).1 0
        (by simpa [← hy0]) (by simpa [← hx0]))
  have hC : N.IsCocircuit C := by
    rw [Matroid.isCocircuit_iff_minimal]
    constructor
    · intro B hB
      by_contra hn
      have hBC : B ⊆ ({(0,0), c} : Set (Fin 3 × Fin 3)) := by
        intro y hy
        rcases (hB.subset_ground hy : y ∈ insert c C) with rfl | hyC
        · simp
        · exact False.elim (hn ⟨y, hyC, hy⟩)
      have he := hB.eq_of_subset_isBase (basis (0,0) rfl) hBC
      exact hn ⟨(0,0), rfl, he ▸ (by simp : (0,0) ∈ ({(0,0), c} : Set (Fin 3 × Fin 3)))⟩
    · intro D hD hDC y hy
      obtain ⟨z, hzD, hzB⟩ := hD {y,c} (basis y hy)
      rcases hzB with rfl | hz
      · exact hzD
      · exact False.elim (hcC (Set.mem_singleton_iff.mp hz ▸ hDC hzD))
  refine ⟨N, c, C, ?_, rfl, hc, hC, ?_⟩
  · have he : M.E \ (M.E \ R) = R := by
      ext x
      simp only [Set.mem_sdiff]
      constructor
      · exact fun h => by_contra fun hn => h.2 ⟨h.1, hn⟩
      · exact fun h => ⟨hR h, fun h' => h'.2 h⟩
    refine ⟨∅, M.E \ R, ?_⟩
    rw [Matroid.contract_empty, Matroid.delete_eq_restrict, he]
  · have he : C = ({(0,0), (0,1), (0,2)} : Set (Fin 3 × Fin 3)) := by
      ext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [C, tripleBlock]
    rw [he, Set.encard_insert_of_notMem (by simp), Set.encard_pair (by decide)]
    norm_num

/-- Restricting to two elements from each of two triples gives the minor
whose only circuits are the two disjoint pairs. -/
theorem matroidThreeParallelTriples_hasTwoPairMinor :
    ∃ N : Matroid (Fin 3 × Fin 3), N ≤m matroidThreeParallelTriples ∧
      N.E = {(0,0), (0,1), (1,0), (1,1)} ∧
      ∀ C, N.IsCircuit C ↔ C = {(0,0), (0,1)} ∨ C = {(1,0), (1,1)} := by
  let R : Set (Fin 3 × Fin 3) := {(0,0), (0,1), (1,0), (1,1)}
  let M := matroidThreeParallelTriples
  have hR : R ⊆ M.E := by rw [show M.E = univ from tripleSum_ground]; exact Set.subset_univ _
  refine ⟨M ↾ R, ?_, rfl, fun C => ?_⟩
  · refine ⟨∅, M.E \ R, ?_⟩
    rw [Matroid.contract_empty, Matroid.delete_eq_restrict]
    congr 1
    ext x
    exact ⟨fun h => ⟨hR h, fun h' => h'.2 h⟩,
      fun h => by_contra fun hn => h.2 ⟨h.1, hn⟩⟩
  rw [Matroid.restrict_isCircuit_iff hR]
  constructor
  · rintro ⟨hC, hCR⟩
    obtain ⟨i, j, k, hjk, rfl⟩ := tripleSum_circuit hC
    have hj : (i,j) ∈ R := hCR (by simp)
    have hk : (i,k) ∈ R := hCR (by simp)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [R, Set.pair_comm]
    all_goals first | exact Or.inl (Set.pair_comm _ _) | exact Or.inr (Set.pair_comm _ _)
  · rintro (rfl | rfl)
    · exact ⟨tripleSum_isCircuit_pair 0 0 1 (by decide), by simp [R]⟩
    · exact ⟨tripleSum_isCircuit_pair 1 0 1 (by decide),
        Set.insert_subset (by simp [R]) (Set.singleton_subset_iff.mpr (by simp [R]))⟩

/-- The three summands are elementary split, but the sum is outside all
four classes on which ordinary Tutte sufficiency is applied. -/
theorem matroidThreeParallelTriples_outside_tutte_classes :
    (∀ i : Fin 3, ¬ HasLoopParallelPairColoopMinor
      (matroidThreeParallelTriples ↾ tripleBlock i)) ∧
    HasLoopParallelPairColoopMinor matroidThreeParallelTriples ∧
    ¬ HasUniformCore matroidThreeParallelTriples ∧
    ¬ IsSchubertMatroid matroidThreeParallelTriples ∧
    ¬ AvoidsLoopTriangleAndDual matroidThreeParallelTriples := by
  let M := matroidThreeParallelTriples
  have hF : matroidIsCyclicFlat M (tripleBlock 0) := tripleSum_cyclicFlat {0}
  have hG : matroidIsCyclicFlat M (tripleBlock 1) := tripleSum_cyclicFlat {1}
  have hU : matroidIsCyclicFlat M (Prod.fst ⁻¹' ({0, 1} : Set (Fin 3))) := tripleSum_cyclicFlat {0, 1}
  refine ⟨tripleBlock_not_forbidden, ?_, tripleSum_not_uniform, ?_, ?_⟩
  · by_contra h
    have hA := properCyclicFlatsAntichain_of_no_loopParallelPairColoopMinor M h
    have h0 : tripleBlock 0 ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(0,0), rfl⟩
    have h0E : tripleBlock 0 ≠ M.E := by
      intro he
      have hx : (1,0) ∈ tripleBlock 0 := by rw [he, show M.E = univ from tripleSum_ground]; simp
      exact (by decide : (1 : Fin 3) ≠ 0) hx
    have hU0 : Prod.fst ⁻¹' ({0,1} : Set (Fin 3)) ≠ (∅ : Set (Fin 3 × Fin 3)) :=
      Set.nonempty_iff_ne_empty.mp ⟨(0,0), Or.inl rfl⟩
    have hUE : Prod.fst ⁻¹' ({0,1} : Set (Fin 3)) ≠ M.E := by
      intro he
      have hx : ((2,0) : Fin 3 × Fin 3) ∈ Prod.fst ⁻¹' ({0,1} : Set (Fin 3)) := by
        rw [he, show M.E = univ from tripleSum_ground]; simp
      have hx' : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 := hx
      exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)) hx'
    have he := hA hF hU h0 h0E hU0 hUE (fun x hx => Or.inl hx)
    have h1 : (1,0) ∈ tripleBlock 0 := by rw [he]; exact Or.inr (by simp)
    exact (by decide : (1 : Fin 3) ≠ 0) h1
  · intro hs
    rcases hs hF hG with h | h
    · exact (by decide : (0 : Fin 3) ≠ 1) (h (show (0,0) ∈ tripleBlock 0 from rfl))
    · exact (by decide : (1 : Fin 3) ≠ 0) (h (show (1,0) ∈ tripleBlock 1 from rfl))
  · exact fun h => (avoidsLoopTriangleAndDual_iff M).mp h |>.2
      matroidThreeParallelTriples_hasColoopParallelTripleMinor

end
end DaisyRips
