/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankEight.Incidence
import DaisyRips.Matroid.SmallNullityRemainder

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Any at most seven parallel classes in a rank-eight dual use at most
their number plus the cap surplus above seven. -/
theorem matroidRankEight_selected_points_mass_bound {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=8) (P : Finset (Finset α))
    (hP : P⊆matroidRankFlatFinsets N 1) (hp : P.card≤7) :
    (∑ F∈P,matroidNonloopMass N F)+(7-P.card)≤
      (matroidRankFlatFinsets N 7).sup (matroidNonloopMass N) := by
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
  have hc := matroidRankEight_flat_mass_add_rank_gap_le_cap N hr _ (hs.trans hp) F hF
  omega

/-- The total excess above singleton weights is at most A - 6 through
cap thirteen. The mass reserve also bounds each class by seven. -/
theorem matroidRankEight_cap_le_thirteen_class_budget {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=8)
    (A : ℕ) (hc : (matroidRankFlatFinsets N 7).sup (matroidNonloopMass N)=A) (hA : A≤13) :
    let P := matroidRankFlatFinsets N 1
    let a := matroidNonloopMass N
    (∀ F∈P, 1≤a F ∧ a F≤7) ∧
    ((P.filter (fun F=>a F=2)).card+2*(P.filter (fun F=>a F=3)).card+
      3*(P.filter (fun F=>a F=4)).card+4*(P.filter (fun F=>a F=5)).card+
      5*(P.filter (fun F=>a F=6)).card+6*(P.filter (fun F=>a F=7)).card≤A-7) := by
  let P := matroidRankFlatFinsets N 1
  let a := matroidNonloopMass N
  have hP (F : Finset α) (hF : F∈P) : 1≤a F ∧ a F≤7 := by
    have h₁ := matroidFinsetRank_le_nonloopMass N F
    rw [((mem_matroidRankFlatFinsets N 1 F).mp hF).2] at h₁
    have h₂ := matroidRankEight_flat_mass_add_rank_gap_le_cap N hr 1 (by decide) F hF
    rw [hc] at h₂
    exact ⟨h₁,by change a F+6≤A at h₂; omega⟩
  let H := P.filter (fun F=>2≤a F)
  have hmass (Q : Finset (Finset α)) (hQ : Q⊆P) (hq : Q.card≤7) :
      (∑ F∈Q,a F)≤Q.card+(A-7) := by
    have hb := matroidRankEight_selected_points_mass_bound N hr Q hQ hq
    rw [hc] at hb
    change (∑ F∈Q,a F)+(7-Q.card)≤A at hb
    omega
  have hH : H.card≤6 := by
    by_contra! hh
    obtain ⟨Q,hQ,hq⟩ := Finset.exists_subset_card_eq (s:=H) (n:=7) (by omega)
    have hb := hmass Q (hQ.trans (Finset.filter_subset _ _)) (by omega)
    have htwo : 2*Q.card≤∑ F∈Q,a F := by
      calc
        2*Q.card = ∑ _F∈Q,(2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ F∈Q,a F := Finset.sum_le_sum fun F hF => (Finset.mem_filter.mp (hQ hF)).2
    omega
  have hh := hmass H (Finset.filter_subset _ _) (by omega)
  have heq : (∑ F∈H,a F) =
      H.card+(P.filter (fun F=>a F=2)).card+2*(P.filter (fun F=>a F=3)).card+
        3*(P.filter (fun F=>a F=4)).card+4*(P.filter (fun F=>a F=5)).card+
      5*(P.filter (fun F=>a F=6)).card+6*(P.filter (fun F=>a F=7)).card := by
    have he (j : ℕ) (hj : 2≤j) : H.filter (fun F=>a F=j)=P.filter (fun F=>a F=j) := by
      ext F
      simp only [H,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hj⟩,h.2⟩⟩
    rw [←he 2 (by decide),←he 3 (by decide),←he 4 (by decide),←he 5 (by decide),←he 6 (by decide),←he 7 (by decide)]
    simp only [Finset.card_eq_sum_ones,Finset.mul_sum,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro F hF
    obtain ⟨hFP,hFa⟩ := Finset.mem_filter.mp hF
    have hbound := (hP F hFP).2
    interval_cases a F <;> simp_all
  change (∀ F∈P, 1≤a F ∧ a F≤7) ∧
    ((P.filter (fun F=>a F=2)).card+2*(P.filter (fun F=>a F=3)).card+
      3*(P.filter (fun F=>a F=4)).card+4*(P.filter (fun F=>a F=5)).card+
      5*(P.filter (fun F=>a F=6)).card+6*(P.filter (fun F=>a F=7)).card≤A-7)
  exact ⟨hP,by omega⟩

/-- Express a sum over class weights at most seven using total mass and
the six nonsingleton counts. -/
theorem sum_weights_one_through_seven {β : Type*} (P : Finset β) (a : β→ℕ)
    (ha : ∀ F∈P, 1≤a F ∧ a F≤7) (v : ℕ→ℚ) :
    let m := (∑ F∈P,a F : ℕ)
    let n₂ := (P.filter (fun F=>a F=2)).card
    let n₃ := (P.filter (fun F=>a F=3)).card
    let n₄ := (P.filter (fun F=>a F=4)).card
    let n₅ := (P.filter (fun F=>a F=5)).card
    let n₆ := (P.filter (fun F=>a F=6)).card
    let n₇ := (P.filter (fun F=>a F=7)).card
    (∑ F∈P,v (a F)) = ((m:ℚ)-(2*n₂+3*n₃+4*n₄+5*n₅+6*n₆+7*n₇:ℕ))*v 1+
      (n₂:ℚ)*v 2+(n₃:ℚ)*v 3+(n₄:ℚ)*v 4+(n₅:ℚ)*v 5+(n₆:ℚ)*v 6+(n₇:ℚ)*v 7 := by
  dsimp only
  have hc (k : ℕ) : ((P.filter (fun F=>a F=k)).card:ℚ) =
      ∑ F∈P,if a F=k then (1:ℚ) else 0 := by
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro F _
    split_ifs <;> simp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,hc,Finset.mul_sum,Finset.sum_mul,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  have ⟨h₁,h₅⟩ := ha F hF
  interval_cases a F <;> norm_num

end
end DaisyRips
