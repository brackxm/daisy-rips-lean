/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! Explicit scalar inverse to the midpoint subdivision of a triangle.
All identities concern actual real weights and finite max/min formulas. -/

namespace DaisyRips

/-- Weight at an original triangle vertex after midpoint subdivision. -/
noncomputable def midpointHub (a : ℝ) : ℝ := max 0 (2*a-1)

/-- Weight at the midpoint of the edge with endpoint weights a and b. -/
noncomputable def midpointEdge (a b : ℝ) : ℝ :=
  max 0 (min (2*a) (min (2*b) (2*a+2*b-1)))

theorem midpointHub_nonneg (a : ℝ) : 0 ≤ midpointHub a := le_max_left _ _
theorem midpointEdge_nonneg (a b : ℝ) : 0 ≤ midpointEdge a b := le_max_left _ _

theorem midpointEdge_comm (a b : ℝ) : midpointEdge a b = midpointEdge b a := by
  unfold midpointEdge
  rw [show 2*b+2*a-1 = 2*a+2*b-1 by ring]
  rw [min_left_comm]

theorem continuous_midpointHub : Continuous midpointHub := by
  unfold midpointHub
  fun_prop

theorem continuous_midpointEdge : Continuous (fun p : ℝ × ℝ => midpointEdge p.1 p.2) := by
  unfold midpointEdge
  fun_prop

/-- At a corner (a >= 1/2), exactly its hub and its two incident edge
midpoints can have positive weight. Boundary equalities are included. -/
theorem midpoint_corner (a b c : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a+b+c=1) (hcorner : (1:ℝ)/2 ≤ a) :
    midpointHub a=2*a-1 ∧ midpointHub b=0 ∧ midpointHub c=0 ∧
      midpointEdge a b=2*b ∧ midpointEdge a c=2*c ∧ midpointEdge b c=0 := by
  have hba : 2*b ≤ 2*a := by linarith
  have hca : 2*c ≤ 2*a := by linarith
  have hab : 2*b ≤ 2*a+2*b-1 := by linarith
  have hac : 2*c ≤ 2*a+2*c-1 := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact max_eq_right (by linarith)
  · exact max_eq_left (by linarith)
  · exact max_eq_left (by linarith)
  · unfold midpointEdge
    rw [min_eq_left hab, min_eq_right hba, max_eq_right (by linarith : 0 ≤ 2*b)]
  · unfold midpointEdge
    rw [min_eq_left hac, min_eq_right hca, max_eq_right (by linarith : 0 ≤ 2*c)]
  · apply max_eq_left
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

/-- On the central triangle, hub weights vanish and each midpoint weight
is one minus twice the weight of the opposite vertex. -/
theorem midpoint_central (a b c : ℝ)
    (ht : a+b+c=1) (ha : a ≤ (1:ℝ)/2) (hb : b ≤ (1:ℝ)/2)
    (hc : c ≤ (1:ℝ)/2) :
    midpointHub a=0 ∧ midpointHub b=0 ∧ midpointHub c=0 ∧
      midpointEdge a b=1-2*c ∧ midpointEdge a c=1-2*b ∧ midpointEdge b c=1-2*a := by
  have edge_formula (x y z : ℝ) (ht' : x+y+z=1)
      (hx : x ≤ (1:ℝ)/2) (hy : y ≤ (1:ℝ)/2) (hz : z ≤ (1:ℝ)/2) :
      midpointEdge x y=1-2*z := by
    unfold midpointEdge
    rw [min_eq_right (by linarith : 2*x+2*y-1 ≤ 2*y)]
    rw [min_eq_right (by linarith : 2*x+2*y-1 ≤ 2*x)]
    rw [max_eq_right (by linarith : 0 ≤ 2*x+2*y-1)]
    linarith
  refine ⟨max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), edge_formula a b c ht ha hb hc, ?_, ?_⟩
  · exact edge_formula a c b (by linarith) ha hc hb
  · exact edge_formula b c a (by linarith) hb hc ha

/-- The six subdivision weights sum to one and recover all three original
probability weights under the affine midpoint map. -/
theorem midpoint_decomposition (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c=1) :
    midpointHub a+midpointHub b+midpointHub c+
      midpointEdge a b+midpointEdge a c+midpointEdge b c=1 ∧
    a=midpointHub a+(midpointEdge a b+midpointEdge a c)/2 ∧
    b=midpointHub b+(midpointEdge a b+midpointEdge b c)/2 ∧
    c=midpointHub c+(midpointEdge a c+midpointEdge b c)/2 := by
  by_cases hA : (1:ℝ)/2 ≤ a
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := midpoint_corner a b c ha hb hc ht hA
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · by_cases hB : (1:ℝ)/2 ≤ b
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := midpoint_corner b a c hb ha hc (by linarith) hB
      rw [midpointEdge_comm b a] at h₄
      rw [h₁,h₂,h₃,h₄,h₅,h₆]
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · by_cases hC : (1:ℝ)/2 ≤ c
      · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := midpoint_corner c a b hc ha hb (by linarith) hC
        rw [midpointEdge_comm c a] at h₄
        rw [midpointEdge_comm c b] at h₅
        rw [h₁,h₂,h₃,h₄,h₅,h₆]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
      · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := midpoint_central a b c ht
          (le_of_lt (lt_of_not_ge hA)) (le_of_lt (lt_of_not_ge hB))
          (le_of_lt (lt_of_not_ge hC))
        rw [h₁,h₂,h₃,h₄,h₅,h₆]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem midpoint_weights_total (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c=1) :
    midpointHub a+midpointHub b+midpointHub c+
      midpointEdge a b+midpointEdge a c+midpointEdge b c=1 :=
  (midpoint_decomposition a b c ha hb hc ht).1

theorem midpoint_reconstruct_left (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c=1) :
    a=midpointHub a+(midpointEdge a b+midpointEdge a c)/2 :=
  (midpoint_decomposition a b c ha hb hc ht).2.1

/-- The inverse formulas recover every prescribed corner-face weight. -/
theorem midpoint_corner_inverse (h m n : ℝ)
    (hh : 0 ≤ h) (hm : 0 ≤ m) (hn : 0 ≤ n) (ht : h+m+n=1) :
    midpointHub (h+(m+n)/2)=h ∧ midpointHub (m/2)=0 ∧ midpointHub (n/2)=0 ∧
      midpointEdge (h+(m+n)/2) (m/2)=m ∧
      midpointEdge (h+(m+n)/2) (n/2)=n ∧ midpointEdge (m/2) (n/2)=0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := midpoint_corner
    (h+(m+n)/2) (m/2) (n/2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨?_,h₂,h₃,?_,?_,h₆⟩ <;> linarith

/-- The inverse formulas recover every prescribed central-face weight. -/
theorem midpoint_central_inverse (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : x+y+z=1) :
    midpointHub ((x+y)/2)=0 ∧ midpointHub ((x+z)/2)=0 ∧ midpointHub ((y+z)/2)=0 ∧
      midpointEdge ((x+y)/2) ((x+z)/2)=x ∧
      midpointEdge ((x+y)/2) ((y+z)/2)=y ∧ midpointEdge ((x+z)/2) ((y+z)/2)=z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := midpoint_central
    ((x+y)/2) ((x+z)/2) ((y+z)/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨h₁,h₂,h₃,?_,?_,?_⟩ <;> linarith

end DaisyRips
