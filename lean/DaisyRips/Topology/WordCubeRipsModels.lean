/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.DaisyCubeModels
import DaisyRips.Combinatorics.CircularSpacingSphereSeries
import DaisyRips.Combinatorics.No111SphereCounts
import DaisyRips.Combinatorics.LadderSphereCounts

open ContinuousMap Finset SimpleGraph
open scoped symmDiff

namespace DaisyRips

/-- The binary-word hypercube, with adjacency given by one bit flip. -/
def binaryWordHypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := hammingDist u v = 1
  symm.symm u v h := by simpa only [hammingDist_comm v u] using h
  loopless.irrefl u h := by simp [hammingDist_self] at h

/-- The induced single-bit graph on a family of length-`n` words. -/
def binaryWordCubeGraph {n : ℕ} (W : Set (Fin n → Bool)) : SimpleGraph W :=
  (binaryWordHypercube n).induce W

theorem hammingDist_eq_support_symmDiff_card {n : ℕ} (u v : Fin n → Bool) :
    hammingDist u v = (bitsSupport u ∆ bitsSupport v).card := by
  simpa only [supportWordBit_bitsSupport] using
    (show hammingDist (supportWordBit (bitsSupport u)) (supportWordBit (bitsSupport v)) = _
      from hammingDist_supportBits (bitsSupport u) (bitsSupport v))

/-- Taking the support is a graph isomorphism on an induced word cube. -/
def binaryWordCubeSupportIso {n : ℕ} {W : Set (Fin n → Bool)} {D : Set (Finset (Fin n))}
    (h : ∀ w, w ∈ W ↔ bitsSupport w ∈ D) :
    binaryWordCubeGraph W ≃g booleanDownsetGraph D where
  toEquiv := {
    toFun := fun w => ⟨bitsSupport w.val, (h w.val).mp w.prop⟩
    invFun := fun s => ⟨supportWordBit s.val, (h _).mpr (by simp [s.prop])⟩
    left_inv := fun w => Subtype.ext (supportWordBit_bitsSupport w.val)
    right_inv := fun s => Subtype.ext (bitsSupport_supportWordBit s.val) }
  map_rel_iff' := by
    intro u v
    change (bitsSupport u.val ∆ bitsSupport v.val).card = 1 ↔ hammingDist u.val v.val = 1
    rw [hammingDist_eq_support_symmDiff_card]

/-- Shortest-walk distance in the induced word graph is Hamming distance
whenever the family of supports is a downset. -/
theorem binaryWordCube_edist_eq_hamming {n : ℕ} {W : Set (Fin n → Bool)}
    {D : Set (Finset (Fin n))} (h : ∀ w, w ∈ W ↔ bitsSupport w ∈ D)
    (hD : DownClosed D) (u v : W) :
    (binaryWordCubeGraph W).edist u v = (hammingDist u.val v.val : ℕ∞) := by
  rw [← graphIso_edist_eq (binaryWordCubeSupportIso h), booleanDownsetGraph_edist_eq hD,
    hammingDist_eq_support_symmDiff_card]
  rfl

/-- For every natural-number radius the two Rips face conditions agree on the words. -/
theorem mem_binaryWordCube_rips_iff {n r : ℕ} {W : Set (Fin n → Bool)}
    {D : Set (Finset (Fin n))} (h : ∀ w, w ∈ W ↔ bitsSupport w ∈ D)
    (hD : DownClosed D) (S : Finset W) :
    S ∈ graphMetricRipsComplex (binaryWordCubeGraph W) r ↔
      S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, hammingDist u.val v.val ≤ r := by
  simp only [mem_graphMetricRipsComplex_iff, binaryWordCube_edist_eq_hamming h hD]
  norm_cast

/-- The scale-two Rips complex for the actual shortest-walk metric of a
nonempty word daisy cube has the counted bouquet model. -/
theorem binaryWordCube_graphMetricSphereModel {n : ℕ} {W : Set (Fin n → Bool)}
    {D : Set (Finset (Fin n))} (h : ∀ w, w ∈ W ↔ bitsSupport w ∈ D)
    (hD : DownClosed D) (hne : D.Nonempty) :
    Nonempty (geometricRealization (graphMetricRipsComplex (binaryWordCubeGraph W) 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount D)) :=
  daisyCube_graphMetricSphereModel (binaryWordCubeSupportIso h) hD hne

/-- Linear spacing requires at least `p` zero coordinates between occupied positions. -/
def linearSpacingWordFamily (p n : ℕ) : Set (Fin n → Bool) :=
  {w | ∀ i j : Fin n, w i = true → w j = true → i < j → i.val + p < j.val}

/-- Circular spacing imposes the same lower bound on both gaps between
two distinct occupied positions. -/
def circularSpacingWordFamily (p n : ℕ) : Set (Fin n → Bool) :=
  {w | ∀ i j : Fin n, w i = true → w j = true → i < j →
    i.val + p < j.val ∧ j.val + p < n + i.val}

theorem mem_linearSpacingWordFamily_iff (p n : ℕ) (w : Fin n → Bool) :
    w ∈ linearSpacingWordFamily p n ↔ bitsSupport w ∈ graphIndependenceFamily (spacingGraph p n) := by
  rw [mem_spacingGraph_independenceFamily]
  simp only [linearSpacingWordFamily, Set.mem_ofPred_eq, bitsSupport,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi j hj hij
    exact h i j hi hj hij
  · intro h i j hi hj hij
    exact h i hi j hj hij

theorem mem_circularSpacingWordFamily_iff (p n : ℕ) (w : Fin n → Bool) :
    w ∈ circularSpacingWordFamily p n ↔
      bitsSupport w ∈ graphIndependenceFamily (circularSpacingGraph p n) := by
  have hm (i : Fin n) : i ∈ bitsSupport w ↔ w i = true := by simp [bitsSupport]
  constructor
  · intro h i hi j hj hne hadj
    rcases lt_or_gt_of_ne hne with hil | hjl
    · have hgap := h i j ((hm _).mp hi) ((hm _).mp hj) hil
      rcases (circularSpacingGraph_adj_of_le hil.le).mp hadj with ⟨_, h | h⟩
      · exact (not_le_of_gt hgap.1) h
      · exact (not_le_of_gt hgap.2) h
    · have hgap := h j i ((hm _).mp hj) ((hm _).mp hi) hjl
      rcases (circularSpacingGraph_adj_of_le hjl.le).mp hadj.symm with ⟨_, h | h⟩
      · exact (not_le_of_gt hgap.1) h
      · exact (not_le_of_gt hgap.2) h
  · intro h i j hi hj hil
    have hgap : ¬ (j.val ≤ i.val + p ∨ n + i.val ≤ j.val + p) :=
      fun hbad => h ((hm _).mpr hi) ((hm _).mpr hj) hil.ne
        ((circularSpacingGraph_adj_of_le hil.le).mpr ⟨hil.ne, hbad⟩)
    exact ⟨lt_of_not_ge (fun h => hgap (Or.inl h)), lt_of_not_ge (fun h => hgap (Or.inr h))⟩

abbrev fibonacciPCubeGraph (p n : ℕ) := binaryWordCubeGraph (linearSpacingWordFamily p n)
abbrev lucasPCubeGraph (p n : ℕ) := binaryWordCubeGraph (circularSpacingWordFamily p n)

/-- The linear `p`-cube's graph-metric multiplicity is the sphere count in
the linear spacing generating series. -/
theorem fibonacciPCube_graphMetricSphereModel (p n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex (fibonacciPCubeGraph p n) 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)))) :=
  binaryWordCube_graphMetricSphereModel (mem_linearSpacingWordFamily_iff p n)
    (graphIndependenceFamily_downClosed _) ⟨∅, by simp [graphIndependenceFamily]⟩

/-- The sphere count for the linear `p`-cube's graph-metric model is an explicit finite sum. -/
theorem fibonacciPCube_graphMetricSphereModel_eq_sum (p n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex (fibonacciPCubeGraph p n) 2) ≃ₕ
      SphereBouquetThree (∑ k ∈ Finset.Icc 3 ((n + p) / (p + 1)),
        (n - p * (k - 1)).choose k * (k.choose 3 + (k - 1).choose 3))) := by
  rw [← spacingSphereCount_eq_sum]
  exact fibonacciPCube_graphMetricSphereModel p n

/-- The circular `p`-cube's graph-metric model has the exact sphere count
from the circular independence formulas. -/
theorem lucasPCube_graphMetricSphereModel (p n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex (lucasPCubeGraph p n) 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph p n)))) :=
  binaryWordCube_graphMetricSphereModel (mem_circularSpacingWordFamily_iff p n)
    (graphIndependenceFamily_downClosed _) ⟨∅, by simp [graphIndependenceFamily]⟩

/-- The circular `p`-cube has a natural sphere count given by an explicit
rational binomial sum. -/
theorem lucasPCube_graphMetricSphereModel_eq_sum (p n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ,
      (c : ℚ) = ∑ k ∈ Finset.Icc 3 (n / (p + 1)),
        ((n : ℚ) / ((n - p * k : ℕ) : ℚ)) * ((n - p * k).choose k : ℚ) *
          ((k.choose 3 + (k - 1).choose 3 : ℕ) : ℚ) ∧
      Nonempty (geometricRealization (graphMetricRipsComplex (lucasPCubeGraph p n) 2) ≃ₕ
        SphereBouquetThree c) :=
  ⟨_, circularSpacingSphereCount_eq_sum p n hn, lucasPCube_graphMetricSphereModel p n⟩

theorem fibonacciCube_graphMetricSphereModel (n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex (fibonacciPCubeGraph 1 n) 2) ≃ₕ
      SphereBouquetThree (fibonacciSphereCount n)) := by
  have hc : explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph 1 n)) =
      fibonacciSphereCount n := by rw [spacingGraph_one, fibonacciSphereCount]
  rw [← hc]
  exact fibonacciPCube_graphMetricSphereModel 1 n

theorem lucasCube_graphMetricSphereModel (n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex (lucasPCubeGraph 1 n) 2) ≃ₕ
      SphereBouquetThree (lucasSphereCount n)) := by
  have hc : explicitGlobalSphereCount (graphIndependenceFamily (circularSpacingGraph 1 n)) =
      lucasSphereCount n := by rw [circularSpacingGraph_one, lucasSphereCount]
  rw [← hc]
  exact lucasPCube_graphMetricSphereModel 1 n

/-- The two order-nine recurrences have different initial data, already at length five. -/
theorem fibonacci_lucasSphereCount_ne_at_five : fibonacciSphereCount 5 ≠ lucasSphereCount 5 := by
  have hc := lucasSphereCount_eq_sum 5 (by decide)
  rw [Finset.Icc_eq_empty_of_lt (by decide : 5 / 2 < 3), Finset.sum_empty] at hc
  have hz : lucasSphereCount 5 = 0 := by exact_mod_cast hc
  rw [fibonacciSphereCount_five, hz]
  decide

/-- The no-`111` cube uses the same graph-metric interpretation of its sphere count. -/
theorem no111Cube_graphMetricSphereModel (n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex
      (binaryWordCubeGraph {w : Fin n → Bool | List.ofFn w ∈ no111Language}) 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (no111Family n))) := by
  apply binaryWordCube_graphMetricSphereModel (D := no111Family n) _
    (no111Family_downClosed n) (no111Family_nonempty n)
  intro w
  simp [no111Family, regularDownsetSlice]

/-- This is the single-coordinate-change graph on the independent sets of the ladder. -/
theorem ladderIndependenceCube_graphMetricSphereModel (n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex
      (booleanDownsetGraph (graphIndependenceFamily (ladderGraph n))) 2) ≃ₕ
      SphereBouquetThree (explicitGlobalSphereCount (graphIndependenceFamily (ladderGraph n)))) := by
  rw [booleanDownsetGraph_rips_eq (graphIndependenceFamily_downClosed _)]
  exact ladderSphereModel n

end DaisyRips
