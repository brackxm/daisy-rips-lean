/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankSeven.Incidence
import DaisyRips.Matroid.SmallNullityRemainder

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Any at most six parallel classes in a rank-seven dual use at most
their number plus the cap surplus above six. -/
theorem matroidRankSeven_selected_points_mass_bound {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=7) (P : Finset (Finset α))
    (hP : P⊆matroidRankFlatFinsets N 1) (hp : P.card≤6) :
    (∑ F∈P,matroidNonloopMass N F)+(6-P.card)≤
      (matroidRankFlatFinsets N 6).sup (matroidNonloopMass N) := by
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
  have hc := matroidRankSeven_flat_mass_add_rank_gap_le_cap N hr _ (hs.trans hp) F hF
  omega

/-- The total class excess at caps six through eight is at most the cap
surplus above six. -/
theorem matroidRankSeven_small_cap_class_budget {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=7)
    (A : ℕ) (hc : (matroidRankFlatFinsets N 6).sup (matroidNonloopMass N)=A) (hA : A≤8) :
    let P := matroidRankFlatFinsets N 1
    let a := matroidNonloopMass N
    (∀ F∈P, 1≤a F ∧ a F≤3) ∧
    ((P.filter (fun F=>a F=2)).card+2*(P.filter (fun F=>a F=3)).card≤A-6) := by
  let P := matroidRankFlatFinsets N 1
  let a := matroidNonloopMass N
  have hP (F : Finset α) (hF : F∈P) : 1≤a F ∧ a F≤3 := by
    have h₁ := matroidFinsetRank_le_nonloopMass N F
    rw [((mem_matroidRankFlatFinsets N 1 F).mp hF).2] at h₁
    have h₂ := matroidRankSeven_flat_mass_add_rank_gap_le_cap N hr 1 (by decide) F hF
    rw [hc] at h₂
    exact ⟨h₁,by change a F+5≤A at h₂; omega⟩
  let H := P.filter (fun F=>2≤a F)
  have hmass (Q : Finset (Finset α)) (hQ : Q⊆P) (hq : Q.card≤6) :
      (∑ F∈Q,a F)≤Q.card+(A-6) := by
    have hb := matroidRankSeven_selected_points_mass_bound N hr Q hQ hq
    rw [hc] at hb
    change (∑ F∈Q,a F)+(6-Q.card)≤A at hb
    omega
  have hH : H.card≤2 := by
    by_contra! hh
    obtain ⟨Q,hQ,hq⟩ := Finset.exists_subset_card_eq (s:=H) (n:=3) (by omega)
    have hb := hmass Q (hQ.trans (Finset.filter_subset _ _)) (by omega)
    have htwo : 2*Q.card≤∑ F∈Q,a F := by
      calc
        2*Q.card = ∑ _F∈Q,(2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ F∈Q,a F := Finset.sum_le_sum fun F hF => (Finset.mem_filter.mp (hQ hF)).2
    omega
  have hh := hmass H (Finset.filter_subset _ _) (by omega)
  have heq : (∑ F∈H,a F) =
      H.card+(P.filter (fun F=>a F=2)).card+2*(P.filter (fun F=>a F=3)).card := by
    have he (j : ℕ) (hj : 2≤j) : H.filter (fun F=>a F=j)=P.filter (fun F=>a F=j) := by
      ext F
      simp only [H,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hj⟩,h.2⟩⟩
    rw [←he 2 (by decide),←he 3 (by decide)]
    simp only [Finset.card_eq_sum_ones,Finset.mul_sum,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro F hF
    obtain ⟨hFP,hFa⟩ := Finset.mem_filter.mp hF
    have hbound := (hP F hFP).2
    interval_cases a F <;> simp_all
  change (∀ F∈P, 1≤a F ∧ a F≤3) ∧
    ((P.filter (fun F=>a F=2)).card+2*(P.filter (fun F=>a F=3)).card≤A-6)
  exact ⟨hP,by omega⟩

/-- A loopless restriction with at most one excess elements has a
spanning transform controlled by two explicit delta combinations. -/
theorem matroidSpanningTransform_value_nonneg_of_nullity_le_one
    {α : Type*} [Fintype α] (N : Matroid α) (hN : ∀ x, ¬N.IsLoop x)
    (r : ℕ) (hr : N.eRank.toNat=r) (hm : N.E.toFinset.card ≤ r + 1)
    (v : ℕ→ℚ)
    (h₀ : 0≤matroidGridDelta v r 0)
    (h₁ : ∀ b : ℕ, 2≤b → b≤ r + 1 →
      0≤((b:ℚ)-1)*matroidGridDelta v r 0+matroidGridDelta v r 1) :
    0≤matroidRemainderLinear v (matroidSpanningTransform N) := by
  let d := N✶.eRank.toNat
  let b := matroidIndependentLayerCount N✶ 1
  let p : Polynomial ℚ := Polynomial.X-1
  have hrd : N.E.toFinset.card=r+d := by
    have h := N.eRank_add_eRank_dual
    rw [←matroidRank_natCast N,←matroidRank_natCast N✶,hr,←Nat.cast_add,
      Set.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h.symm
  have hd : d≤1 := by omega
  have hbc : b≤ r+d := by
    dsimp only [b]
    rw [matroidIndependentLayerCount_one,←hrd]
    apply Finset.card_le_card
    intro x hx
    simpa only [Matroid.dual_ground,Set.mem_toFinset] using (Finset.mem_filter.mp hx).2.mem_ground
  have hbd (h : 0<d) : d<b := by
    apply matroidRank_lt_independentLayerCount_one_of_no_coloops N✶ h
    intro x hx
    exact hN x (by simpa only [Matroid.dual_dual] using hx.dual_isLoop)
  have htrans := matroidSpanningTransform_eq_dual_independent_layers N
  rw [hrd] at htrans
  change matroidSpanningTransform N=∑ k∈Finset.range (d+1),
    (matroidIndependentLayerCount N✶ k:ℚ) • p^(r+d-k) at htrans
  rcases (show d=0 ∨ d=1 by omega) with h | h
  · rw [h] at htrans
    have he : matroidSpanningTransform N=p^r := by
      simpa only [Nat.add_zero,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,
        matroidIndependentLayerCount_zero,Nat.cast_one,one_smul] using htrans
    rw [he]
    rw [←matroidRemainderLinear_delta] at h₀
    simpa only [pow_zero,one_mul,p] using h₀
  · have he : matroidSpanningTransform N =
        ((b:ℚ)-1) • (Polynomial.X^0*p^r) + Polynomial.X^1*p^r := by
      rw [h] at htrans
      rw [htrans]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
        matroidIndependentLayerCount_zero,Nat.cast_one,one_smul,Nat.add_sub_cancel]
      simp only [p,b,Polynomial.smul_eq_C_mul,Polynomial.C_sub,map_one,pow_succ]
      ring
    rw [he,map_add,map_smul,smul_eq_mul]
    simp only [p,matroidRemainderLinear_delta]
    exact h₁ b (by have := hbd (by omega); omega) (by omega)

/-- Apply the low-nullity test to actual flats after removing the loops
from the restriction ground. -/
theorem matroidSupportTransform_value_nonneg_of_nullity_le_one
    {α : Type*} [Fintype α] (N : Matroid α) (F : Finset α) (r : ℕ)
    (hF : F∈matroidRankFlatFinsets N r) (hm : matroidNonloopMass N F≤ r + 1)
    (v : ℕ→ℚ)
    (h₀ : 0≤matroidGridDelta v r 0)
    (h₁ : ∀ b : ℕ, 2≤b → b≤ r + 1 →
      0≤((b:ℚ)-1)*matroidGridDelta v r 0+matroidGridDelta v r 1) :
    0≤matroidRemainderLinear v (matroidSupportTransform N F) := by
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
  rw [heq]
  exact matroidSpanningTransform_value_nonneg_of_nullity_le_one P hP r hR
    (by rwa [hE]) v h₀ h₁

end
end DaisyRips
