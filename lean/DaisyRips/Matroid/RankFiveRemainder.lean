/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankSix.Incidence
import DaisyRips.Matroid.RankRemainder

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

theorem matroidRankFiveValue_eq_supportTransform {α : Type*} [Fintype α]
    (N : Matroid α) (v : ℕ→ℚ) (hv0 : v 0=0) (F : Finset α)
    (hF : F∈matroidRankFlatFinsets N 5) :
    matroidRankFiveValue N v F=matroidRemainderLinear v (matroidSupportTransform N F) := by
  obtain ⟨hf,hr⟩:=(mem_matroidRankFlatFinsets N 5 F).mp hF
  have h:=congrArg (matroidRemainderLinear v) (matroidSupportTransform_sum N F hf)
  rw [hr] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    matroidFlatsBelow,matroidRankFlatFinsets_below_zero N F hf,
    matroidRankFlatFinsets_below_self N F hf 5 hr,Finset.sum_singleton,
    matroidSupportTransform_loops,map_add,map_sum,matroidRemainderLinear_X_pow] at h
  have h1 : matroidRemainderLinear v 1=0 := by
    simpa only [pow_zero,hv0] using matroidRemainderLinear_X_pow v 0
  have he1 : (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 1 F,matroidRankOneValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankOneValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he2 : (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 2 F,matroidRankTwoValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankTwoValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he3 : (∑ G∈matroidFlatsBelow N 3 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 3 F,matroidRankThreeValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankThreeValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  have he4 : (∑ G∈matroidFlatsBelow N 4 F,matroidRemainderLinear v (matroidSupportTransform N G)) =
      ∑ G∈matroidFlatsBelow N 4 F,matroidRankFourValue N v G :=
    Finset.sum_congr rfl (fun G hG =>
      (matroidRankFourValue_eq_supportTransform N v hv0 G (Finset.mem_filter.mp hG).1).symm)
  change v (matroidNonloopMass N F)=matroidRemainderLinear v 1+
    (∑ G∈matroidFlatsBelow N 1 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 2 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 3 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    (∑ G∈matroidFlatsBelow N 4 F,matroidRemainderLinear v (matroidSupportTransform N G))+
    matroidRemainderLinear v (matroidSupportTransform N F) at h
  rw [h1,he1,he2,he3,he4,zero_add] at h
  unfold matroidRankFiveValue
  linarith only [h]

/-- Finite-grid fifth differences control the rank-five closure remainder
on the actual nonloop support of the flat. -/
theorem matroidRankFiveValue_nonneg_of_delta_five {α : Type*} [Fintype α]
    (N : Matroid α) (F : Finset α) (hF : F∈matroidRankFlatFinsets N 5)
    (v : ℕ→ℚ) (hv0 : v 0=0)
    (hΔ : ∀ z, z+5≤matroidNonloopMass N F → 0≤matroidGridDelta v 5 z) :
    0≤matroidRankFiveValue N v F := by
  rw [matroidRankFiveValue_eq_supportTransform N v hv0 F hF]
  obtain ⟨hf,hr⟩ := (mem_matroidRankFlatFinsets N 5 F).mp hF
  apply matroidSupportTransform_value_nonneg N F hf
  simpa only [hr] using hΔ

end
end DaisyRips
