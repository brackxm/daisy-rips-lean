/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.HyperplaneCap

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- A selection of at most `r` point classes uses at most its size plus
the cap surplus above hyperplane rank `r`. -/
theorem matroidSelectedPoints_mass_bound {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (hr : N.eRank.toNat = r+1) (P : Finset (Finset α))
    (hP : P⊆matroidRankFlatFinsets N 1) (hp : P.card≤ r) :
    (∑ F∈P,matroidNonloopMass N F)+(r-P.card)≤
      matroidHyperplaneCap N := by
  let S := P.biUnion id
  let F := matroidClosureFinset N S
  have hu (Q : Finset (Finset α)) (hQ : Q⊆matroidRankFlatFinsets N 1) :
      matroidFinsetRank N (Q.biUnion id)≤Q.card := by
    induction Q using Finset.induction_on with
    | empty => simp [matroidFinsetRank]
    | @insert R Q hR ih =>
      rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hR]
      have hRq := ((mem_matroidRankFlatFinsets N 1 R).mp (hQ (Finset.mem_insert_self _ _))).2
      have hb := ih (Finset.subset_insert _ _ |>.trans hQ)
      have ha := N.eRk_union_le_eRk_add_eRk (R:Set α) (Q.biUnion id : Finset α)
      rw [←Finset.coe_union,←matroidFinsetRank_natCast,
        ←matroidFinsetRank_natCast,←matroidFinsetRank_natCast,hRq,←Nat.cast_add] at ha
      have hh : matroidFinsetRank N (R∪Q.biUnion id)≤1+matroidFinsetRank N (Q.biUnion id) := by
        exact_mod_cast ha
      change matroidFinsetRank N (R∪Q.biUnion id)≤Q.card+1
      omega
  have hs := hu P hP
  change matroidFinsetRank N S≤P.card at hs
  have hf := matroidClosureFinset_isFlat N S
  have hF : F∈matroidRankFlatFinsets N (matroidFinsetRank N S) :=
    (mem_matroidRankFlatFinsets N _ F).mpr ⟨hf,matroidClosureFinset_rank N S⟩
  have hSF : S⊆F := matroidSubset_closureFinset N S (by
    intro x hx
    obtain ⟨R,hR,hxR⟩ := Finset.mem_biUnion.mp hx
    exact matroidFlatFinset_subset_ground N R ((mem_matroidRankFlatFinsets N _ _).mp (hP hR)).1 hxR)
  have hPF : P⊆matroidFlatsBelow N 1 F := by
    intro R hR
    exact Finset.mem_filter.mpr ⟨hP hR,fun x hx => hSF (Finset.mem_biUnion.mpr ⟨R,hR,hx⟩)⟩
  have hSum := Finset.sum_le_sum_of_subset hPF (f:=matroidNonloopMass N)
  rw [←matroidNonloopMass_eq_sum_points N F hf] at hSum
  have hc := matroidFlat_mass_add_rank_gap_le_cap N r _ hr (hs.trans hp) F hF
  omega

private theorem exists_heaviest_subset {ι : Type*} (P : Finset ι) (a : ι → ℕ) (k : ℕ)
    (hk : k≤P.card) : ∃ Q : Finset ι, Q⊆P ∧ Q.card=k ∧
      ∀ F∈Q, ∀ G∈P, G∉Q → a G≤a F := by
  obtain ⟨Q,hQ,hmax⟩ := Finset.exists_max_image (P.powersetCard k)
    (fun Q => ∑ F∈Q,a F) (Finset.powersetCard_nonempty.mpr hk)
  obtain ⟨hQP,hQc⟩ := Finset.mem_powersetCard.mp hQ
  refine ⟨Q,hQP,hQc,?_⟩
  intro F hF G hG hGQ
  let R := insert G (Q.erase F)
  have hGR : G∉Q.erase F := fun h => hGQ (Finset.mem_of_mem_erase h)
  have hRP : R⊆P := Finset.insert_subset hG ((Finset.erase_subset _ _).trans hQP)
  have hRc : R.card=k := by
    rw [show R=insert G (Q.erase F) from rfl,Finset.card_insert_of_notMem hGR,
      Finset.card_erase_of_mem hF,hQc]
    have hh : 0<Q.card := Finset.card_pos.mpr ⟨F,hF⟩
    omega
  have h := hmax R (Finset.mem_powersetCard.mpr ⟨hRP,hRc⟩)
  rw [show R=insert G (Q.erase F) from rfl,Finset.sum_insert hGR] at h
  have hs := Finset.sum_erase_add Q a hF
  omega

/-- Reserve a minimum class among the heaviest `r` classes and charge
the other classes by their deviations above the reserved mass. -/
theorem matroidClassCharge_lt_of_profiles {α : Type*} [Fintype α]
    (N : Matroid α) (r : ℕ) (hr : N.eRank.toNat = r+1) (hrpos : 0 < r) (A g : ℕ) (hg : 0<g)
    (hc : matroidHyperplaneCap N=A)
    (hm : (∑ F∈matroidRankFlatFinsets N 1,matroidNonloopMass N F)=A+g)
    (p : ℕ→ℚ) (target : ℚ)
    (hrest : ∀ t b : ℕ, 0<t → t≤b → r*b≤A → p t≤(t:ℚ)/b*p b)
    (hgap : ∀ b : ℕ, 0<b → r*b≤A →
      ∀ xs : List ℕ, xs.length=(r-1) → xs.sum≤A-r*b →
        ((A+g:ℕ):ℚ)/b*p b+
          (xs.map (fun j => p (b+j)-((b+j:ℕ):ℚ)/b*p b)).sum<target) :
    (∑ F∈matroidRankFlatFinsets N 1,p (matroidNonloopMass N F))<target := by
  let P := matroidRankFlatFinsets N 1
  let a := matroidNonloopMass N
  have hP : r≤P.card := by
    by_contra! h
    have hb := matroidSelectedPoints_mass_bound N r hr P Finset.Subset.rfl (by omega)
    rw [hc,hm] at hb
    omega
  obtain ⟨Q,hQP,hQc,hQmax⟩ := exists_heaviest_subset P a r hP
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image Q a hQne
  let b := a W
  have hpos (F : Finset α) (hF : F ∈ P) : 0 < a F := by
    have h := matroidFinsetRank_le_nonloopMass N F
    rw [((mem_matroidRankFlatFinsets N 1 F).mp hF).2] at h
    exact h
  have hb : 0<b := hpos W (hQP hW)
  have hQsum : (∑ F∈Q,a F)≤A := by
    have h := matroidSelectedPoints_mass_bound N r hr Q hQP (by omega)
    rw [hc,hQc,Nat.sub_self,add_zero] at h
    exact h
  have hbA : r*b≤A := by
    calc
      r*b = ∑ _∈Q,b := by simp [hQc]
      _ ≤ ∑ F∈Q,a F := Finset.sum_le_sum hmin
      _ ≤ A := hQsum
  let R := Q.erase W
  let xs := R.toList.map (fun F => a F-b)
  have hRc : R.card=(r-1) := by dsimp only [R]; rw [Finset.card_erase_of_mem hW,hQc]
  have hxs : xs.length=(r-1) := by simp [xs,hRc]
  have hsplit : (∑ F∈R,(a F-b))+r*b=(∑ F∈Q,a F) := by
    have hsum : (∑ F∈R,(a F-b))+(r-1)*b=∑ F∈R,a F := by
      rw [show (r-1)*b = ∑ _∈R,b by simp [hRc],←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun F hF => Nat.sub_add_cancel (hmin F (Finset.mem_of_mem_erase hF))
    have hw := Finset.sum_erase_add Q a hW
    change (∑ F∈R,a F)+b=∑ F∈Q,a F at hw
    have he : (r-1)*b+b=r*b := by
      calc
        _ = (r-1)*b+1*b := by simp
        _ = r*b := by rw [← Nat.add_mul, Nat.sub_add_cancel hrpos]
    omega
  have hxsMass : xs.sum≤A-r*b := by
    have he : xs.sum=(∑ F∈R,(a F-b)) := by
      rw [show xs.sum = (R.toList.map (fun F => a F-b)).sum from rfl,
        ← List.sum_toFinset _ R.nodup_toList,Finset.toList_toFinset]
    rw [he]
    omega
  have htarget := hgap b hb hbA xs hxs hxsMass
  let base (F : Finset α) := (a F:ℚ)/b*p b
  have hdeviation : (xs.map (fun j => p (b+j)-((b+j:ℕ):ℚ)/b*p b)).sum =
      ∑ F∈R,(p (a F)-base F) := by
    rw [show xs=R.toList.map (fun F=>a F-b) from rfl,List.map_map,
      ← List.sum_toFinset _ R.nodup_toList,Finset.toList_toFinset]
    apply Finset.sum_congr rfl
    intro F hF
    have hle : b≤a F := hmin F (Finset.mem_of_mem_erase hF)
    simp only [Function.comp_apply,Nat.add_sub_of_le hle,base]
  have hbase : (∑ F∈P,base F)=((A+g:ℕ):ℚ)/b*p b := by
    change (∑ F∈P,(a F:ℚ)/b*p b)=_
    have he : (∑ F∈P,a F)=A+g := hm
    simp only [←Finset.sum_mul,←Finset.sum_div,←Nat.cast_sum,he]
  have hnon : (∑ F∈P\R,p (a F))≤∑ F∈P\R,base F := by
    apply Finset.sum_le_sum
    intro F hF
    obtain ⟨hFP,hFR⟩ := Finset.mem_sdiff.mp hF
    by_cases hEq : F=W
    · subst F
      have hb₀ : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
      change p b≤(b:ℚ)/b*p b
      rw [div_self hb₀,one_mul]
    · have hFQ : F∉Q := fun h => hFR (Finset.mem_erase.mpr ⟨hEq,h⟩)
      exact hrest _ _ (hpos F hFP) (hQmax W hW F hFP hFQ) hbA
  have hRP : R⊆P := (Finset.erase_subset _ _).trans hQP
  have hsplitP := Finset.sum_sdiff hRP (f:=fun F=>p (a F))
  have hsplitBase := Finset.sum_sdiff hRP (f:=base)
  rw [hbase] at hsplitBase
  rw [hdeviation,Finset.sum_sub_distrib] at htarget
  linarith only [hsplitP,hsplitBase,htarget,hnon]

end
end DaisyRips
