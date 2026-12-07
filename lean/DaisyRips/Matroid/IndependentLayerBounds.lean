/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.RankThreeRemainder

open Set Finset Polynomial
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Count each independent extension once per marked element. In a
coloop-free matroid, the complement of the closure of an independent
(j)-set has at least rank minus (j) plus one elements. -/
theorem matroidIndependentLayerCount_extension_bounds {α : Type*} [Fintype α]
    (N : Matroid α) (hc : ∀ x, ¬N.IsColoop x)
    (j : ℕ) (hj : j < N.eRank.toNat) :
    (N.eRank.toNat-j+1)*matroidIndependentLayerCount N j ≤
        (j+1)*matroidIndependentLayerCount N (j+1) ∧
    (j+1)*matroidIndependentLayerCount N (j+1) ≤
        (matroidIndependentLayerCount N 1-j)*matroidIndependentLayerCount N j := by
  let P := matroidIndependentLayerFinsets N j
  let B := matroidIndependentLayerFinsets N (j+1)
  let C := matroidClosureFinset N
  let ext (I : Finset α) := N.E.toFinset \ C I
  have emem (I : Finset α) (x : α) :
      x∈ext I ↔ x∈N.E \ N.closure (I : Set α) := by
    simp [ext,C,matroidClosureFinset]
  have e_notMem (I : Finset α) (hi : N.Indep (I : Set α)) (x : α) (he : x∈ext I) :
      x∉I := fun hx => ((emem I x).mp he).2 (N.subset_closure _ hi.subset_ground hx)
  have e_bounds (I : Finset α) (hI : I∈P) :
      N.eRank.toNat-j+1 ≤ (ext I).card ∧
        (ext I).card ≤ matroidIndependentLayerCount N 1-j := by
    obtain ⟨hi,hiCard⟩ := (mem_matroidIndependentLayerFinsets N j I).mp hI
    have hRank : matroidFinsetRank N (C I)=j := by
      rw [matroidClosureFinset_rank, (matroidFinsetRank_eq_card_iff N I).mpr hi, hiCard]
    have hOutside (J : Set α) (hJ : N.IsBase J) :
        N.eRank.toNat-j ≤ (J.toFinset \ C I).card := by
      have hjcard : J.toFinset.card=N.eRank.toNat := by
        simpa only [Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast] using
          congrArg ENat.toNat hJ.encard_eq_eRank
      have hInt : (J.toFinset ∩ C I).card ≤ j := by
        have hint : N.Indep ((J.toFinset ∩ C I : Finset α) : Set α) :=
          hJ.indep.subset (by simp [Finset.coe_inter])
        rw [← (matroidFinsetRank_eq_card_iff N _).mpr hint, ← hRank]
        exact matroidFinsetRank_mono N _ _ Finset.inter_subset_right
      have hsplit := Finset.card_sdiff_add_card_inter J.toFinset (C I)
      omega
    have hsub (J : Set α) (hJ : N.IsBase J) : J.toFinset \ C I ⊆ ext I := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Set.mem_toFinset.mpr (hJ.subset_ground (Set.mem_toFinset.mp hx.1)),hx.2⟩
    constructor
    · by_contra! hsmall
      obtain ⟨J,hJ⟩ := N.exists_isBase
      have hpos : 0 < (ext I).card :=
        (Nat.sub_pos_of_lt hj).trans_le ((hOutside J hJ).trans (Finset.card_le_card (hsub J hJ)))
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
      refine hc x (Matroid.isColoop_iff_forall_mem_isBase.mpr fun J hJ => ?_)
      have hEq : J.toFinset \ C I = ext I :=
        Finset.eq_of_subset_of_card_le (hsub J hJ) ((show (ext I).card ≤ N.eRank.toNat-j by omega).trans (hOutside J hJ))
      exact Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hEq.symm ▸ hx)).1
    · let U := Finset.univ.filter (fun x : α => N.IsNonloop x)
      have hcard : U.card = matroidIndependentLayerCount N 1 :=
        (matroidIndependentLayerCount_one N).symm
      have hIU : I ⊆ U := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.isNonloop_of_mem hx⟩
      have hExt : ext I ⊆ U \ I := by
        intro x hx
        have hnot := e_notMem I hi x hx
        have hi' := (hi.insert_indep_iff_of_notMem hnot).mpr ((emem I x).mp hx)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.isNonloop_of_mem (Set.mem_insert _ _)⟩,hnot⟩
      simpa only [Finset.card_sdiff_of_subset hIU, hcard, hiCard] using Finset.card_le_card hExt
  have hcount : (P.sigma ext).card = (B.sigma id).card := by
    apply Finset.card_nbij' (fun x => (⟨insert x.2 x.1,x.2⟩ : Σ _ : Finset α, α))
      (fun x => (⟨x.1.erase x.2,x.2⟩ : Σ _ : Finset α, α))
    · rintro ⟨I,x⟩ hx
      obtain ⟨hI,hx⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hi,hcard⟩ := (mem_matroidIndependentLayerFinsets N j I).mp hI
      have hnot := e_notMem I hi x hx
      exact Finset.mem_sigma.mpr ⟨(mem_matroidIndependentLayerFinsets N (j+1) _).mpr
        ⟨by simpa only [Finset.coe_insert] using
            (hi.insert_indep_iff_of_notMem hnot).mpr ((emem I x).mp hx),
          by rw [Finset.card_insert_of_notMem hnot,hcard]⟩, Finset.mem_insert_self _ _⟩
    · rintro ⟨J,x⟩ hx
      obtain ⟨hJ,hx⟩ := Finset.mem_sigma.mp hx
      change x∈J at hx
      obtain ⟨hj,hcard⟩ := (mem_matroidIndependentLayerFinsets N (j+1) J).mp hJ
      have hi := hj.subset (show ((J.erase x : Finset α) : Set α) ⊆ J from Finset.erase_subset _ _)
      have hnot : x∉((J.erase x : Finset α) : Set α) := Finset.notMem_erase _ _
      have hinsert : N.Indep (insert x ((J.erase x : Finset α) : Set α)) := by
        rw [← Finset.coe_insert,Finset.insert_erase hx]
        exact hj
      exact Finset.mem_sigma.mpr ⟨(mem_matroidIndependentLayerFinsets N j _).mpr
        ⟨hi,by rw [Finset.card_erase_of_mem hx,hcard]; omega⟩,
        (emem (J.erase x) x).mpr ((hi.insert_indep_iff_of_notMem hnot).mp hinsert)⟩
    · rintro ⟨I,x⟩ hx
      obtain ⟨hI,hx⟩ := Finset.mem_sigma.mp hx
      have hnot := e_notMem I ((mem_matroidIndependentLayerFinsets N j I).mp hI).1 x hx
      simp [Finset.erase_insert hnot]
    · rintro ⟨J,x⟩ hx
      have hm : x∈J := (Finset.mem_sigma.mp hx).2
      simp [Finset.insert_erase hm]
  simp only [Finset.card_sigma] at hcount
  change (∑ I∈P,(ext I).card) = ∑ J∈B,J.card at hcount
  rw [Finset.sum_congr rfl (fun J hJ => ((mem_matroidIndependentLayerFinsets N (j+1) J).mp hJ).2),
    Finset.sum_const, nsmul_eq_mul, mul_comm] at hcount
  change (∑ I∈P,(ext I).card) = (j+1)*matroidIndependentLayerCount N (j+1) at hcount
  rw [← hcount]
  constructor
  · calc
      _ = ∑ _I∈P,(N.eRank.toNat-j+1) := by simp [P,matroidIndependentLayerCount,mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun I hI => (e_bounds I hI).1
  · calc
      _ ≤ ∑ _I∈P,(matroidIndependentLayerCount N 1-j) :=
        Finset.sum_le_sum fun I hI => (e_bounds I hI).2
      _ = _ := by simp [P,matroidIndependentLayerCount,mul_comm]

/-- The actual nonloop restriction of a flat supplies the dual layer
counts for its support transform. -/
theorem matroidSupportTransform_dual_layer_data {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (r : ℕ) (hF : F∈matroidRankFlatFinsets N r)
    (v : ℕ → ℚ) :
    let s := matroidNonloopMass N F
    let e := s-r
    ∃ D : Matroid α, D.E.toFinset.card = s ∧ D.eRank.toNat = e ∧
      (∀ x, ¬D.IsColoop x) ∧
      matroidRemainderLinear v (matroidSupportTransform N F) =
        ∑ j∈Finset.range (e+1), (matroidIndependentLayerCount D j:ℚ)*matroidGridDelta v (s-j) 0 := by
  obtain ⟨hf,hr⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
  let S := F\N.loops.toFinset
  let P := N ↾ (S:Set α)
  have hE : P.E.toFinset=S := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    exact Matroid.restrict_ground_eq
  have hR : P.eRank.toNat=r := by
    have hcl : matroidClosureFinset N S=matroidClosureFinset N F := by
      apply Set.toFinset_congr
      simp [S]
    have ht := congrArg (matroidFinsetRank N) hcl
    simp only [matroidClosureFinset_rank,hr] at ht
    rw [show P.eRank=N.eRk (S:Set α) by simp [P,Matroid.eRank_restrict]]
    exact ht
  have hP (x : α) : ¬P.IsLoop x := by
    intro hx
    obtain ⟨hx,he⟩ := Matroid.restrict_isLoop_iff.mp hx
    obtain ⟨hXF,hXL⟩ := Finset.mem_sdiff.mp (show x∈S from hx)
    apply he.elim
    · intro h
      exact hXL (Set.mem_toFinset.mpr h)
    · intro hn
      exact hn (Set.mem_toFinset.mp (matroidFlatFinset_subset_ground N F hf hXF))
  have heq : matroidSupportTransform N F=matroidSpanningTransform P := by
    unfold matroidSupportTransform matroidSpanningTransform
    rw [hE,hR]
    congr 1
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨ht,hcl⟩
      refine ⟨ht,?_⟩
      have h := congrArg (matroidFinsetRank N) hcl
      rw [matroidClosureFinset_rank,hr] at h
      simpa only [P,matroidFinsetRank,N.restrict_eRk_eq (show (T:Set α)⊆(S:Set α) from ht)] using h
    · rintro ⟨ht,h⟩
      have ht' : matroidFinsetRank N T=r := by
        simpa only [P,matroidFinsetRank,N.restrict_eRk_eq (show (T:Set α)⊆(S:Set α) from ht)] using h
      exact ⟨ht,matroidClosureFinset_eq_flat_of_rank_eq N T F hf
        (ht.trans Finset.sdiff_subset) (ht'.trans hr.symm)⟩
  dsimp only
  have hcard : P.E.toFinset.card=matroidNonloopMass N F := by rw [hE]; rfl
  have hD : P✶.eRank.toNat=matroidNonloopMass N F-r := by
    have h := P.eRank_add_eRank_dual
    rw [← matroidRank_natCast P,← matroidRank_natCast P✶,hR,← Nat.cast_add,
      Set.encard_eq_coe_toFinset_card,hcard] at h
    have h' : r+P✶.eRank.toNat=matroidNonloopMass N F := by exact_mod_cast h
    omega
  refine ⟨P✶,by rw [Set.toFinset_congr P.dual_ground,hcard],hD,
    fun x h => hP x (by simpa only [Matroid.dual_dual] using h.dual_isLoop),?_⟩
  rw [heq,matroidSpanningTransform_eq_dual_independent_layers,hD,hcard,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.map_smul, smul_eq_mul]
  congr 1
  simpa only [pow_zero,one_mul] using matroidRemainderLinear_delta v (matroidNonloopMass N F-j) 0

end
end DaisyRips
