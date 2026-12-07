/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.StarConeScalar
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Exact scalar recovery when every vertex has a distinct nonadjacent
partner. In particular this handles noncomplete graphs on at most two
vertices, independently of any homotopy-equivalence construction. -/

namespace DaisyRips

section StarConeSmall

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonadjacent coordinate supplies the uniform-background lower bound,
so exact recovery does not require three vertices in this case. -/
theorem starConeLeaf_shift_eq_of_nonadj (K : SimpleGraph V) (b : V → ℝ)
    (σ : Finset V) (hσ : σ.card ≤ 2)
    (hcl : ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → K.Adj v w)
    (hb : ∀ v, 0 ≤ b v) (hs : ∀ v, v ∉ σ → b v = 0)
    {α : ℝ} (hα : 0 ≤ α)
    (hNonadj : ∀ v, ∃ w, w ≠ v ∧ ¬ K.Adj v w) (v : V) :
    starConeLeaf K (fun w => α + b w) v = b v := by
  have htlow : α ≤ starConeThreshold K (fun w => α + b w) v := by
    obtain ⟨w, hw, hn⟩ := hNonadj v
    exact (by linarith [hb w] : α ≤ α + b w).trans
      (starConeThreshold_nonadj K (fun w => α + b w) hw hn)
  by_cases hv : v ∈ σ
  · have htup : starConeThreshold K (fun w => α + b w) v ≤ α := by
      apply starConeThreshold_le K (fun w => α + b w) v hα
      · intro w hw hn
        have hws : w ∉ σ := fun h => hn (hcl v hv w h hw.symm)
        simp [hs w hws]
      · intro w z hw hz hwz
        rcases starCone_pair_outside hσ hv hw hz hwz with h | h
        · exact (min_le_left _ _).trans (by simp [hs w h])
        · exact (min_le_right _ _).trans (by simp [hs z h])
    have ht := le_antisymm htup htlow
    unfold starConeLeaf
    rw [ht]
    have heq : α + b v - α = b v := by ring
    rw [heq, max_eq_right (hb v)]
  · rw [hs v hv]
    apply starConeLeaf_eq_zero
    simpa [hs v hv] using htlow

/-- A noncomplete graph on at most two vertices is necessarily an edgeless
pair, so every vertex has a distinct nonadjacent partner. -/
theorem starCone_nonadj_of_card_le_two_not_clique (K : SimpleGraph V)
    (hcard : Fintype.card V ≤ 2) (hnot : ¬ K.IsClique Set.univ) :
    ∀ v, ∃ w, w ≠ v ∧ ¬ K.Adj v w := by
  classical
  have hex : ∃ a b : V, a ≠ b ∧ ¬ K.Adj a b := by
    by_contra h
    apply hnot
    intro a _ b _ hab
    by_contra hn
    exact h ⟨a, b, hab, hn⟩
  obtain ⟨a, b, hab, hn⟩ := hex
  intro v
  have hvab : v = a ∨ v = b := by
    by_contra h
    have hav : a ≠ v := fun hav => h (Or.inl hav.symm)
    have hbv : b ≠ v := fun hbv => h (Or.inr hbv.symm)
    have hc : 2 < (Finset.univ : Finset V).card :=
      Finset.two_lt_card_iff.mpr ⟨a, b, v, Finset.mem_univ a,
        Finset.mem_univ b, Finset.mem_univ v, hab, hav, hbv⟩
    rw [Finset.card_univ] at hc
    omega
  rcases hvab with rfl | rfl
  · exact ⟨b, hab.symm, hn⟩
  · exact ⟨a, hab, fun h => hn (K.adj_symm h)⟩

/-- Exact uniform-background recovery for every small noncomplete graph. -/
theorem starConeLeaf_shift_eq_of_card_le_two_not_clique
    (K : SimpleGraph V) (b : V → ℝ)
    (σ : Finset V) (hσ : σ.card ≤ 2)
    (hcl : ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → K.Adj v w)
    (hb : ∀ v, 0 ≤ b v) (hs : ∀ v, v ∉ σ → b v = 0)
    {α : ℝ} (hα : 0 ≤ α) (hcard : Fintype.card V ≤ 2)
    (hnot : ¬ K.IsClique Set.univ) (v : V) :
    starConeLeaf K (fun w => α + b w) v = b v :=
  starConeLeaf_shift_eq_of_nonadj K b σ hσ hcl hb hs hα
    (starCone_nonadj_of_card_le_two_not_clique K hcard hnot) v

end StarConeSmall
end DaisyRips
