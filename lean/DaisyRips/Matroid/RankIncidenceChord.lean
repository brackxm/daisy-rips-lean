/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.RankIncidenceLoss

open Finset Set
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

private theorem incidence_below_zero {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F : Set α)) (v : ℕ → ℚ) (hv₀ : v 0 = 0) :
    (∑ G ∈ matroidFlatsBelow N 0 F, matroidFlatIncidenceValue N v G) = 0 := by
  simp only [matroidFlatsBelow, matroidRankFlatFinsets_below_zero N F hF, Finset.sum_singleton,
    matroidFlatIncidenceValue, matroidSupportTransform_loops]
  simpa only [pow_zero, hv₀] using matroidRemainderLinear_X_pow v 0

private theorem incidence_below_self {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (r : ℕ) (hF : F ∈ matroidRankFlatFinsets N r)
    (v : ℕ → ℚ) (hv₀ : v 0 = 0) (hr : 0 < r) :
    v (matroidNonloopMass N F) =
      (∑ j ∈ Finset.range (r-1), ∑ G ∈ matroidFlatsBelow N (j+1) F,
        matroidFlatIncidenceValue N v G) + matroidFlatIncidenceValue N v F := by
  obtain ⟨hf, hFr⟩ := (mem_matroidRankFlatFinsets N r F).mp hF
  have h := congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hFr, Finset.sum_range_succ, show r=(r-1)+1 by omega, Finset.sum_range_succ'] at h
  simp only [matroidRemainderLinear_X_pow, map_add, map_sum] at h
  have he : matroidFlatsBelow N r F = {F} := matroidRankFlatFinsets_below_self N F hf r hFr
  rw [← show r=(r-1)+1 by omega, he, Finset.sum_singleton] at h
  change v (matroidNonloopMass N F) =
      ((∑ j ∈ Finset.range (r-1), ∑ G ∈ matroidFlatsBelow N (j+1) F,
        matroidFlatIncidenceValue N v G) +
        (∑ G ∈ matroidFlatsBelow N 0 F, matroidFlatIncidenceValue N v G)) +
        matroidFlatIncidenceValue N v F at h
  rwa [incidence_below_zero N F hf v hv₀, add_zero] at h

private theorem incidence_point_value {α : Type*} [Fintype α] (N : Matroid α)
    (v : ℕ → ℚ) (hv₀ : v 0 = 0) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 1) :
    matroidFlatIncidenceValue N v F = v (matroidNonloopMass N F) := by
  exact (matroidRankOneValue_eq_supportTransform N v hv₀ F hF).symm

private theorem incidence_point_chord_sum {α : Type*} [Fintype α] (N : Matroid α)
    (F : Finset α) (hF : N.IsFlat (F : Set α)) (A : ℕ) (B : ℚ)
    (v k : ℕ → ℚ) (hv₀ : v 0 = 0) (hk₀ : k 0 = 0)
    (hv : ∀ P ∈ matroidRankFlatFinsets N 1, v (matroidNonloopMass N P) =
        (matroidNonloopMass N P:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N P)*k (matroidNonloopMass N P)) :
    (∑ P ∈ matroidFlatsBelow N 1 F, matroidFlatIncidenceValue N v P) =
      (matroidNonloopMass N F:ℚ)/A*B -
        ∑ P ∈ matroidFlatsBelow N 1 F, ((A:ℚ)-matroidNonloopMass N P)*matroidFlatIncidenceValue N k P := by
  have hmass : (matroidNonloopMass N F:ℚ) =
      ∑ P ∈ matroidFlatsBelow N 1 F, (matroidNonloopMass N P:ℚ) := by
    exact_mod_cast matroidNonloopMass_eq_sum_points N F hF
  have he (P : Finset α) (hP : P ∈ matroidFlatsBelow N 1 F) :
      matroidFlatIncidenceValue N v P =
        (matroidNonloopMass N P:ℚ)/A*B - ((A:ℚ)-matroidNonloopMass N P)*matroidFlatIncidenceValue N k P := by
    have h := (Finset.mem_filter.mp hP).1
    rw [incidence_point_value N v hv₀ P h, incidence_point_value N k hk₀ P h, hv P h]
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hmass]

/-- Within a rank-`r` flat, the chord transformation leaves only the last
two rank layers after cancellation. The point term is handled separately. -/
theorem matroidFlatIncidenceValue_chord {α : Type*} [Fintype α] (N : Matroid α)
    (r : ℕ) (hr : 2 ≤ r) (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N r)
    (A : ℕ) (B : ℚ) (v k : ℕ → ℚ) (hv₀ : v 0 = 0) (hk₀ : k 0 = 0)
    (hv : ∀ G j, 1 ≤ j → j ≤ r → G ∈ matroidRankFlatFinsets N j →
      v (matroidNonloopMass N G) = (matroidNonloopMass N G:ℚ)/A*B -
        ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    matroidFlatIncidenceValue N v F =
      (∑ G ∈ matroidFlatsBelow N (r-1) F,
        ((matroidNonloopMass N F:ℚ)-matroidNonloopMass N G)*matroidFlatIncidenceValue N k G) -
      ((A:ℚ)-matroidNonloopMass N F)*matroidFlatIncidenceValue N k F := by
  induction r using Nat.strong_induction_on generalizing F with
  | ind r ih =>
    obtain ⟨q, rfl⟩ : ∃ q, r=q+2 := ⟨r-2, by omega⟩
    have hf := ((mem_matroidRankFlatFinsets N (q+2) F).mp hF).1
    let s : ℚ := matroidNonloopMass N F
    let K := matroidFlatIncidenceValue N k
    let a (j : ℕ) := ∑ G ∈ matroidFlatsBelow N j F, ((A:ℚ)-matroidNonloopMass N G)*K G
    let c (j : ℕ) := ∑ G ∈ matroidFlatsBelow N j F, (s-matroidNonloopMass N G)*K G
    have hsplit (j : ℕ) :
        a j = ((A:ℚ)-s)*(∑ G ∈ matroidFlatsBelow N j F, K G)+c j := by
      unfold a c
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hlow (j : ℕ) (hj : j<q) :
        (∑ G ∈ matroidFlatsBelow N (j+2) F, matroidFlatIncidenceValue N v G) =
          c (j+1)-a (j+2) := by
      unfold c a
      rw [Finset.sum_congr (rfl : matroidFlatsBelow N (j+2) F = _) (fun G hG => ih (j+2) (by omega) (by omega) G
        (Finset.mem_filter.mp hG).1 (fun H i hi₁ hi₂ hH => hv H i hi₁ (by omega) hH)),
        Finset.sum_sub_distrib]
      simp only [show j+2-1=j+1 by omega, K]
      rw [matroidRankCover_weighted_incidence N F hf (j+1)]
    have hvsum := incidence_below_self N F (q+2) hF v hv₀ (by omega)
    rw [show q+2-1=q+1 by omega, Finset.sum_range_succ'] at hvsum
    rw [Finset.sum_congr rfl (fun j hj => hlow j (Finset.mem_range.mp hj)),
      incidence_point_chord_sum N F hf A B v k hv₀ hk₀
        (fun P hP => hv P 1 le_rfl (by omega) hP),
      Finset.sum_sub_distrib] at hvsum
    have hksum := incidence_below_self N F (q+2) hF k hk₀ (by omega)
    rw [show q+2-1=q+1 by omega] at hksum
    have ha :
        (∑ j ∈ Finset.range (q+1), a (j+1)) =
          ((A:ℚ)-s)*(∑ j ∈ Finset.range (q+1), ∑ G ∈ matroidFlatsBelow N (j+1) F, K G) +
            ∑ j ∈ Finset.range (q+1), c (j+1) := by
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrepr := hv F (q+2) (by omega) le_rfl hF
    change v (matroidNonloopMass N F) = s/A*B-((A:ℚ)-s)*k (matroidNonloopMass N F) at hrepr
    change v (matroidNonloopMass N F) =
      ((∑ j ∈ Finset.range q, c (j+1)) - (∑ j ∈ Finset.range q, a (j+2)) +
        (s/A*B-a 1)) + matroidFlatIncidenceValue N v F at hvsum
    change k (matroidNonloopMass N F) =
      (∑ j ∈ Finset.range (q+1), ∑ G ∈ matroidFlatsBelow N (j+1) F, K G) + K F at hksum
    change matroidFlatIncidenceValue N v F = c (q+2-1) - ((A:ℚ)-s)*K F
    rw [show q+2-1=q+1 by omega]
    have hca : (∑ j ∈ Finset.range (q+1), c (j+1)) =
        (∑ j ∈ Finset.range q, c (j+1)) + c (q+1) := Finset.sum_range_succ ..
    have haa : (∑ j ∈ Finset.range (q+1), a (j+1)) =
        (∑ j ∈ Finset.range q, a (j+2)) + a 1 := Finset.sum_range_succ' ..
    rw [hca, haa] at ha
    linear_combination hrepr - hvsum - ((A:ℚ)-s)*hksum + ha

/-- A chord application removes the highest rank from the bound and
leaves its weighted remainder with a negative sign. -/
theorem matroidRankIncidenceSum_chord {α : Type*} [Fintype α] (N : Matroid α)
    (r : ℕ) (hr : 2 ≤ r) (A : ℕ) (B : ℚ) (v k : ℕ → ℚ) (hv₀ : v 0 = 0) (hk₀ : k 0 = 0)
    (hv : ∀ G j, 1 ≤ j → j ≤ r → G ∈ matroidRankFlatFinsets N j →
      v (matroidNonloopMass N G) = (matroidNonloopMass N G:ℚ)/A*B -
        ((A:ℚ)-matroidNonloopMass N G)*k (matroidNonloopMass N G)) :
    let m := (matroidNonloopMass N N.E.toFinset:ℚ)
    matroidRankIncidenceSum N v (r+1) = m/A*B + (m-A)*matroidRankIncidenceSum N k r -
      ∑ F ∈ matroidRankFlatFinsets N r,
        ((A:ℚ)-matroidNonloopMass N F)*matroidFlatIncidenceValue N k F := by
  obtain ⟨q, rfl⟩ : ∃ q, r=q+2 := ⟨r-2, by omega⟩
  dsimp only
  let m := (matroidNonloopMass N N.E.toFinset:ℚ)
  let K := matroidFlatIncidenceValue N k
  let a (j : ℕ) := ∑ G ∈ matroidRankFlatFinsets N j, ((A:ℚ)-matroidNonloopMass N G)*K G
  let c (j : ℕ) := ∑ G ∈ matroidRankFlatFinsets N j, (m-matroidNonloopMass N G)*K G
  have hsplit (j : ℕ) :
      c j = (m-A)*(∑ G ∈ matroidRankFlatFinsets N j, K G)+a j := by
    unfold c a
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hterms (j : ℕ) (hj : j<q+1) :
      (∑ G ∈ matroidRankFlatFinsets N (j+2), matroidFlatIncidenceValue N v G) =
        c (j+1)-a (j+2) := by
    unfold c a
    rw [Finset.sum_congr (rfl : matroidRankFlatFinsets N (j+2) = _) (fun G hG =>
      matroidFlatIncidenceValue_chord N (j+2) (by omega) G hG A B v k hv₀ hk₀
        (fun H i hi₁ hi₂ hH => hv H i hi₁ (by omega) hH)), Finset.sum_sub_distrib]
    simp only [show j+2-1=j+1 by omega, K]
    rw [matroidRankCover_global_incidence N (j+1)]
  have hpoint := incidence_point_chord_sum N N.E.toFinset (matroidGround_isFlat_finset N)
    A B v k hv₀ hk₀ (fun P hP => hv P 1 le_rfl (by omega) hP)
  have hzero (w : ℕ→ℚ) (hw : w 0=0) : (∑ G ∈ matroidRankFlatFinsets N 0,
      matroidFlatIncidenceValue N w G) = 0 := by
    rw [← matroidFlatsBelow_ground N 0]
    exact incidence_below_zero N _ (matroidGround_isFlat_finset N) w hw
  have hc : (∑ j ∈ Finset.range (q+1), c (j+1)) =
      (m-A)*(∑ j ∈ Finset.range (q+1), ∑ G ∈ matroidRankFlatFinsets N (j+1), K G) +
        ∑ j ∈ Finset.range (q+1), a (j+1) := by
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ha : (∑ j ∈ Finset.range (q+1), a (j+2))+a 1 =
      (∑ j ∈ Finset.range (q+1), a (j+1))+a (q+2) := by
    calc
      _ = (∑ j ∈ Finset.range ((q+1)+1), a (j+1)) := (Finset.sum_range_succ' ..).symm
      _ = _ := Finset.sum_range_succ ..
  have expand (w : ℕ → ℚ) (hw : w 0=0) (n : ℕ) :
      matroidRankIncidenceSum N w (n+1) =
        ∑ j ∈ Finset.range n, ∑ G ∈ matroidRankFlatFinsets N (j+1),
          matroidFlatIncidenceValue N w G := by
    unfold matroidRankIncidenceSum
    rw [Finset.sum_range_succ', hzero w hw, add_zero]
  rw [expand v hv₀ (q+2), expand k hk₀ (q+1),
    Finset.sum_range_succ' (fun j => ∑ G ∈ matroidRankFlatFinsets N (j+1),
      matroidFlatIncidenceValue N v G) (q+1)]
  rw [Finset.sum_congr rfl (fun j hj => hterms j (Finset.mem_range.mp hj)),
    Finset.sum_sub_distrib, ← matroidFlatsBelow_ground N 1, hpoint, matroidFlatsBelow_ground N 1]
  change ((∑ j ∈ Finset.range (q+1), c (j+1)) - (∑ j ∈ Finset.range (q+1), a (j+2))) +
    (m/A*B-a 1) = m/A*B+(m-A)*(∑ j ∈ Finset.range (q+1),
      ∑ G ∈ matroidRankFlatFinsets N (j+1), K G)-a (q+2)
  linear_combination hc - ha

/-- Iterate the chord bound through `d` ranks, down to the point sum.
The sign condition is only needed strictly below the cap. -/
theorem matroidRankIncidenceSum_chord_iterate {α : Type*} [Fintype α] (N : Matroid α)
    (A g d : ℕ) (hm : matroidNonloopMass N N.E.toFinset=A+g)
    (B : ℕ → ℚ) (v : ℕ → ℕ → ℚ) (hv₀ : ∀ j, v j 0=0)
    (hstep : ∀ j : ℕ, j < d → ∀ (F : Finset α) (r : ℕ), 1 ≤ r → r ≤ d+1-j → F ∈ matroidRankFlatFinsets N r →
      v j (matroidNonloopMass N F) = (matroidNonloopMass N F:ℚ)/A*B j -
        ((A:ℚ)-matroidNonloopMass N F)*v (j+1) (matroidNonloopMass N F))
    (hcap : ∀ (F : Finset α) (r : ℕ), r ≤ d+1 → F ∈ matroidRankFlatFinsets N r → matroidNonloopMass N F ≤ A)
    (hsign : ∀ j : ℕ, j < d → ∀ F ∈ matroidRankFlatFinsets N (d+1-j), matroidNonloopMass N F < A →
      0≤matroidFlatIncidenceValue N (v (j+1)) F) :
    matroidRankIncidenceSum N (v 0) (d+2) ≤
      (matroidNonloopMass N N.E.toFinset:ℚ)/A*(∑ j ∈ Finset.range d, (g:ℚ)^j*B j) +
        (g:ℚ)^d*∑ F∈matroidRankFlatFinsets N 1, v d (matroidNonloopMass N F) := by
  induction d generalizing B v with
  | zero =>
    have hzero := incidence_below_zero N N.E.toFinset (matroidGround_isFlat_finset N) (v 0) (hv₀ 0)
    rw [matroidFlatsBelow_ground] at hzero
    simp only [matroidRankIncidenceSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, mul_zero, pow_zero, one_mul, hzero]
    exact (Finset.sum_congr rfl fun F hF => incidence_point_value N (v 0) (hv₀ 0) F hF).le
  | succ d ih =>
    have hrepr := matroidRankIncidenceSum_chord N (d+2) (by omega) A (B 0) (v 0) (v 1)
      (hv₀ 0) (hv₀ 1) (fun F r hr₁ hr₂ hF => hstep 0 (by omega) F r hr₁ (by omega) hF)
    dsimp only at hrepr
    have hmass : (matroidNonloopMass N N.E.toFinset:ℚ)-A=(g:ℚ) := by
      rw [hm, Nat.cast_add]
      ring
    rw [hmass] at hrepr
    have hdrop : 0 ≤ ∑ F ∈ matroidRankFlatFinsets N (d+2),
        ((A:ℚ)-matroidNonloopMass N F)*matroidFlatIncidenceValue N (v 1) F := by
      apply Finset.sum_nonneg
      intro F hF
      have hb := hcap F (d+2) (by omega) hF
      by_cases hlt : matroidNonloopMass N F<A
      · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hb))
          (hsign 0 (by omega) F (by simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.sub_zero] using hF) hlt)
      · rw [show matroidNonloopMass N F=A by omega, sub_self, zero_mul]
    have hnext := ih (fun j => B (j+1)) (fun j => v (j+1)) (fun j => hv₀ (j+1))
      (fun j hj F r hr₁ hr₂ hF => hstep (j+1) (by omega) F r hr₁ (by omega) hF)
      (fun F r hr hF => hcap F r (by omega) hF)
      (fun j hj F hF hlt => by
        have he : d+1-j=d+1+1-(j+1) := by omega
        exact hsign (j+1) (by omega) F (he ▸ hF) hlt)
    have hfirst : matroidRankIncidenceSum N (v 0) (d+3) ≤
        (matroidNonloopMass N N.E.toFinset:ℚ)/A*B 0 + (g:ℚ)*matroidRankIncidenceSum N (v 1) (d+2) := by
      rw [hrepr]
      exact sub_le_self _ hdrop
    have hg : (0:ℚ) ≤ g := by positivity
    have hsum :
        (∑ j ∈ Finset.range d, (g:ℚ)^(j+1)*B (j+1)) =
          (g:ℚ)*(∑ j ∈ Finset.range d, (g:ℚ)^j*B (j+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    refine hfirst.trans ((add_le_add
      (le_refl ((matroidNonloopMass N N.E.toFinset:ℚ)/A*B 0))
      (mul_le_mul_of_nonneg_left hnext hg)).trans_eq ?_)
    rw [Finset.sum_range_succ', hsum, pow_succ]
    simp only [pow_zero, one_mul]
    ring

end
end DaisyRips
