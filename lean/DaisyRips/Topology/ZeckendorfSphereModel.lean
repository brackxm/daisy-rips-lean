/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.DaisyCubeModels
import DaisyRips.Combinatorics.SpacingSphereSeries
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Finset.Sort

open Finset SimpleGraph ContinuousMap
open scoped symmDiff

namespace DaisyRips

/-- Zeckendorf representations supported on the first n Fibonacci indices
starting with F₂. The list records the occupied indices in descending order. -/
abbrev BoundedZeckendorf (n : ℕ) :=
  {l : List ℕ // l.IsZeckendorfRep ∧ ∀ a ∈ l, a < n + 2}

/-- The first n Fibonacci coordinates represent exactly the natural numbers below Fₙ₊₂. -/
def boundedZeckendorfValueEquiv (n : ℕ) : BoundedZeckendorf n ≃ Fin (Nat.fib (n + 2)) where
  toFun L := ⟨(L.val.map Nat.fib).sum, L.prop.1.sum_fib_lt (by
    intro a ha
    have hamem := List.mem_of_mem_head? ha
    rcases List.mem_append.mp hamem with h | h
    · exact L.prop.2 a h
    · rw [List.mem_singleton] at h
      subst a
      omega)⟩
  invFun k := ⟨Nat.zeckendorf k.val, Nat.isZeckendorfRep_zeckendorf _, by
    intro a ha
    by_contra! h
    have hle : Nat.fib a ≤ ((Nat.zeckendorf k.val).map Nat.fib).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)
    rw [Nat.sum_zeckendorf_fib] at hle
    exact k.isLt.not_ge ((Nat.fib_mono h).trans hle)⟩
  left_inv L := Subtype.ext (Nat.zeckendorf_sum_fib L.prop.1)
  right_inv k := Fin.ext (Nat.sum_zeckendorf_fib k.val)

local instance zeckendorfGapTransitive : IsTrans ℕ (fun a b => b + 2 ≤ a) where
  trans _ _ _ hab hbc := by omega

private def fibonacciIndexEmbedding (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => i.val + 2, fun i j h => Fin.ext (by change i.val + 2 = j.val + 2 at h; omega)⟩

private def fibonacciSupportIndices {n : ℕ} (S : Finset (Fin n)) : List ℕ :=
  (S.sort (· ≥ ·)).map (fibonacciIndexEmbedding n)

private theorem fibonacciSupportIndices_toFinset {n : ℕ} (S : Finset (Fin n)) :
    (fibonacciSupportIndices S).toFinset = S.map (fibonacciIndexEmbedding n) := by
  ext j
  simp [fibonacciSupportIndices, Finset.mem_map, List.mem_map, Finset.mem_sort]

private theorem fibonacciSupportIndices_bounded {n : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ graphIndependenceFamily (SimpleGraph.pathGraph n)) :
    (fibonacciSupportIndices S).IsZeckendorfRep ∧
      ∀ a ∈ fibonacciSupportIndices S, a < n + 2 := by
  have hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i.val + 1 < j.val :=
    (mem_spacingGraph_independenceFamily 1 n S).mp (by rwa [spacingGraph_one])
  refine ⟨?_, ?_⟩
  · rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [fibonacciSupportIndices, List.pairwise_map]
      have hsort := Finset.sortedGT_sort S
      apply hsort.pairwise.imp_of_mem
      intro i j hi hj hji
      have hgap := hs j ((Finset.mem_sort _).mp hj) i ((Finset.mem_sort _).mp hi) hji
      change j.val + 2 + 2 ≤ i.val + 2
      omega
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_singleton] at hb
      subst b
      change 0 + 2 ≤ i.val + 2
      omega
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.add_lt_add_right i.isLt 2

private theorem pairwise_or_of_mem {α : Type*} {R : α → α → Prop}
    {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c t ih =>
    obtain ⟨hc, ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hac | hat
    · subst a
      rcases List.mem_cons.mp hb with hbc | hbt
      · exact (hne hbc.symm).elim
      · exact Or.inl (hc _ hbt)
    · rcases List.mem_cons.mp hb with hbc | hbt
      · subst b
        exact Or.inr (hc _ hat)
      · exact ih ht hat hbt

/-- The nonconsecutive supports of the path are exactly the bounded
Zeckendorf representations, via their lists of occupied Fibonacci indices. -/
noncomputable def fibonacciSupportZeckendorfEquiv (n : ℕ) :
    graphIndependenceFamily (SimpleGraph.pathGraph n) ≃ BoundedZeckendorf n := by
  classical
  let f (S : graphIndependenceFamily (SimpleGraph.pathGraph n)) : BoundedZeckendorf n :=
    ⟨fibonacciSupportIndices S.val, fibonacciSupportIndices_bounded S.prop⟩
  apply Equiv.ofBijective f
  constructor
  · intro S T h
    apply Subtype.ext
    apply Finset.map_injective (fibonacciIndexEmbedding n)
    rw [← fibonacciSupportIndices_toFinset, ← fibonacciSupportIndices_toFinset]
    exact congrArg (List.toFinset ∘ Subtype.val) h
  · intro L
    obtain ⟨hrep, hbound⟩ := L.prop
    rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append] at hrep
    have hlow (a : ℕ) (ha : a ∈ L.val) : 2 ≤ a := by
      simpa using hrep.2.2 a ha 0 (by simp)
    let e := fibonacciIndexEmbedding n
    let S : Finset (Fin n) := Finset.univ.filter (fun i => e i ∈ L.val)
    have hS (i : Fin n) : i ∈ S ↔ e i ∈ L.val := by simp [S]
    have hm : S.map e = L.val.toFinset := by
      ext a
      rw [Finset.mem_map, List.mem_toFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hS i).mp hi
      · intro ha
        have hlo := hlow a ha
        let i : Fin n := ⟨a - 2, by have := hbound a ha; omega⟩
        have hia : e i = a := by
          change a - 2 + 2 = a
          omega
        exact ⟨i, (hS i).mpr (hia.symm ▸ ha), hia⟩
    have hface : S ∈ graphIndependenceFamily (SimpleGraph.pathGraph n) := by
      rw [← spacingGraph_one, mem_spacingGraph_independenceFamily]
      intro i hi j hj hij
      have hi' := (hS i).mp hi
      have hj' := (hS j).mp hj
      have hne : e i ≠ e j := fun he => (ne_of_lt hij) (e.injective he)
      have h := pairwise_or_of_mem hrep.1 hi' hj' hne
      change j.val + 2 + 2 ≤ i.val + 2 ∨ i.val + 2 + 2 ≤ j.val + 2 at h
      omega
    refine ⟨⟨S, hface⟩, Subtype.ext ?_⟩
    change fibonacciSupportIndices S = L.val
    have hnodup : L.val.Nodup := hrep.1.imp (fun h => by omega)
    rw [fibonacciSupportIndices, Finset.map_sort e S (· ≥ ·) (· ≥ ·), hm]
    · exact (List.toFinset_sort (· ≥ ·) hnodup).mpr (hrep.1.imp (fun h => by omega))
    · intro i _ j _
      change j ≤ i ↔ j.val + 2 ≤ i.val + 2
      omega

/-- Hamming adjacency on the occupied Fibonacci indices. -/
def zeckendorfWordGraph (n : ℕ) : SimpleGraph (BoundedZeckendorf n) where
  Adj A B := (A.val.toFinset ∆ B.val.toFinset).card = 1
  symm.symm A B h := by simpa only [symmDiff_comm B.val.toFinset A.val.toFinset] using h
  loopless.irrefl A h := by simp at h

private theorem fibonacciSupportZeckendorfEquiv_symmDiff_card (n : ℕ)
    (S T : graphIndependenceFamily (SimpleGraph.pathGraph n)) :
    ((fibonacciSupportZeckendorfEquiv n S).val.toFinset ∆
      (fibonacciSupportZeckendorfEquiv n T).val.toFinset).card = (S.val ∆ T.val).card := by
  have h (U : graphIndependenceFamily (SimpleGraph.pathGraph n)) :
      ((fibonacciSupportZeckendorfEquiv n) U).val.toFinset =
        U.val.map (fibonacciIndexEmbedding n) :=
    fibonacciSupportIndices_toFinset U.val
  rw [h, h, Finset.map_eq_image, Finset.map_eq_image]
  rw [← Finset.image_symmDiff _ _ (fibonacciIndexEmbedding n).injective,
    Finset.card_image_of_injective _ (fibonacciIndexEmbedding n).injective]

/-- Reindexing the occupied coordinates by their Fibonacci indices preserves Hamming edges. -/
noncomputable def fibonacciSupportZeckendorfGraphIso (n : ℕ) :
    booleanDownsetGraph (graphIndependenceFamily (SimpleGraph.pathGraph n)) ≃g
      zeckendorfWordGraph n := by
  refine ⟨fibonacciSupportZeckendorfEquiv n, ?_⟩
  intro S T
  change ((fibonacciSupportZeckendorfEquiv n S).val.toFinset ∆
    (fibonacciSupportZeckendorfEquiv n T).val.toFinset).card = 1 ↔
      (S.val ∆ T.val).card = 1
  rw [fibonacciSupportZeckendorfEquiv_symmDiff_card]

theorem zeckendorfWordGraph_edist_eq (n : ℕ) (A B : BoundedZeckendorf n) :
    (zeckendorfWordGraph n).edist A B = (A.val.toFinset ∆ B.val.toFinset).card := by
  let e := fibonacciSupportZeckendorfGraphIso n
  obtain ⟨S, rfl⟩ := e.surjective A
  obtain ⟨T, rfl⟩ := e.surjective B
  rw [graphIso_edist_eq e, booleanDownsetGraph_edist_eq (graphIndependenceFamily_downClosed _)]
  exact congrArg (fun k : ℕ => (k : ℕ∞))
    (fibonacciSupportZeckendorfEquiv_symmDiff_card n S T).symm

/-- The Fibonacci sphere count is also the scale-two graph-metric Rips count
of the bounded Zeckendorf representations. -/
theorem zeckendorfWordGraph_sphereModel (n : ℕ) :
    Nonempty (geometricRealization (graphMetricRipsComplex (zeckendorfWordGraph n) 2) ≃ₕ
      SphereBouquetThree (fibonacciSphereCount n)) := by
  classical
  apply daisyCube_graphMetricSphereModel (fibonacciSupportZeckendorfGraphIso n).symm
    (graphIndependenceFamily_downClosed _)
  exact ⟨∅, by simp [graphIndependenceFamily]⟩

end DaisyRips
