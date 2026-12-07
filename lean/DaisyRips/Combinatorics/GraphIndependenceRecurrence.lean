/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PolynomialModels
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open Finset Polynomial
open scoped Classical

namespace DaisyRips

/-- The vertex set after deleting the closed neighborhood of v. -/
def graphOutsideClosedNeighborhood {α : Type*} (G : SimpleGraph α) (v : α) : Set α :=
  {x | x ≠ v ∧ ¬ G.Adj v x}

private theorem indep_map_subtype {α : Type*} (G : SimpleGraph α) (s : Set α)
    (I : Finset s) :
    (G.induce s).IsIndepSet (I : Set s) ↔
      G.IsIndepSet (I.map (Function.Embedding.subtype (· ∈ s)) : Finset α) := by
  constructor
  · intro h x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact h ha hb (fun he => hne (congrArg Subtype.val he))
  · intro h x hx y hy hne
    exact h (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      (fun he => hne (Subtype.ext he))

private theorem sum_indep_induce {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (G : SimpleGraph α) (s : Set α) [Fintype s] (w : ℕ → β) :
    (∑ I ∈ (graphIndependenceFamily (G.induce s)).toFinset, w I.card) =
      ∑ I ∈ (Finset.univ : Finset α).powerset,
        if (I : Set α) ⊆ s ∧ G.IsIndepSet (I : Set α) then w I.card else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun I _ => I.map (Function.Embedding.subtype (· ∈ s)))
  · intro I hI
    exact Finset.mem_filter.mpr ⟨by simp, Finset.map_subtype_subset I,
      (indep_map_subtype G s I).mp (Set.mem_toFinset.mp hI)⟩
  · intro I _ J _ h
    exact Finset.map_injective _ h
  · intro I hI
    obtain ⟨_, hs, hi⟩ := Finset.mem_filter.mp hI
    have hmap : (I.subtype (· ∈ s)).map (Function.Embedding.subtype (· ∈ s)) = I :=
      Finset.subtype_map_of_mem hs
    refine ⟨I.subtype (· ∈ s), Set.mem_toFinset.mpr ((indep_map_subtype G s _).mpr ?_), hmap⟩
    rwa [hmap]
  · intro I _
    rw [Finset.card_map]

private theorem indep_insert_vertex {α : Type*} [DecidableEq α] (G : SimpleGraph α) (v : α)
    (I : Finset α) (hv : v ∉ I) :
    G.IsIndepSet (insert v I : Finset α) ↔
      (I : Set α) ⊆ graphOutsideClosedNeighborhood G v ∧ G.IsIndepSet (I : Set α) := by
  rw [Finset.coe_insert]
  constructor
  · intro h
    refine ⟨fun x hx => ⟨fun he => hv (he ▸ hx), ?_⟩, h.mono (Set.subset_insert _ _)⟩
    exact h (by simp) (Set.mem_insert_of_mem _ hx) (fun he => hv (he.symm ▸ hx))
  · rintro ⟨hs, hi⟩ x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxI
    · exact (hs ((Set.mem_insert_iff.mp hy).resolve_left hxy.symm)).2
    · rcases Set.mem_insert_iff.mp hy with rfl | hyI
      · exact fun h => (hs hxI).2 h.symm
      · exact hi hxI hyI hxy

/-- Split independent sets into those avoiding v and those obtained by
inserting v into an independent set outside its closed neighborhood. -/
theorem graphIndependence_sum_delete_neighborhood
    {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β] (G : SimpleGraph α) (v : α) [Fintype {x // x ≠ v}]
    [Fintype (graphOutsideClosedNeighborhood G v)] (w : ℕ → β) :
    (∑ I ∈ (graphIndependenceFamily G).toFinset, w I.card) =
      (∑ I ∈ (graphIndependenceFamily (G.induce {x | x ≠ v})).toFinset, w I.card) +
      ∑ I ∈ (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v))).toFinset,
        w (I.card+1) := by
  rw [sum_indep_induce G {x | x ≠ v} w,
    sum_indep_induce G (graphOutsideClosedNeighborhood G v) (fun n => w (n+1))]
  have hfamily : (graphIndependenceFamily G).toFinset =
      (Finset.univ : Finset α).powerset.filter (fun I : Finset α => G.IsIndepSet (I : Set α)) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact Set.mem_toFinset
  rw [hfamily, Finset.sum_filter]
  let S := (Finset.univ : Finset α).erase v
  have he : insert v S = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hv : v ∉ S := Finset.notMem_erase _ _
  conv_lhs => rw [← he, Finset.sum_powerset_insert hv]
  have hS (I : Finset α) : I ⊆ S ↔ v ∉ I := by
    simp [S, Finset.subset_erase]
  have hd (I : Finset α) : ((I : Set α) ⊆ {x | x ≠ v}) ↔ v ∉ I := by
    constructor
    · intro h hvI
      exact h hvI rfl
    · intro h x hx heq
      exact h (heq ▸ hx)
  have hc (I : Finset α) : ((I : Set α) ⊆ graphOutsideClosedNeighborhood G v) → v ∉ I :=
    fun h hvI => (h hvI).1 rfl
  have hsum (p : Finset α → Prop) [DecidablePred p] (hp : ∀ I, p I → v ∉ I) (f : Finset α → β) :
      (∑ I ∈ (Finset.univ : Finset α).powerset, if p I then f I else 0) =
        ∑ I ∈ S.powerset, if p I then f I else 0 := by
    simp only [← Finset.sum_filter]
    congr 1
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, hS]
    exact ⟨fun h => ⟨hp I h, h⟩, And.right⟩
  rw [hsum (fun I => (I : Set α) ⊆ {x | x ≠ v} ∧ G.IsIndepSet (I : Set α))
    (fun I h => (hd I).mp h.1) (fun I => w I.card),
    hsum (fun I => (I : Set α) ⊆ graphOutsideClosedNeighborhood G v ∧ G.IsIndepSet (I : Set α))
      (fun I h => hc I h.1) (fun I => w (I.card+1))]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro I hI
    have hvI := (hS I).mp (Finset.mem_powerset.mp hI)
    simp only [hd, hvI, not_false_eq_true, true_and]
  · apply Finset.sum_congr rfl
    intro I hI
    have hvI := (hS I).mp (Finset.mem_powerset.mp hI)
    simp only [indep_insert_vertex G v I hvI, Finset.card_insert_of_notMem hvI]

/-- The independence polynomial satisfies I_G = I_{G-v} + X I_{G-N[v]}. -/
theorem graphIndependencePolynomial_delete_neighborhood {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) [Fintype {x // x ≠ v}]
    [Fintype (graphOutsideClosedNeighborhood G v)] :
    faceEnumerator (graphIndependenceFamily G) =
      faceEnumerator (graphIndependenceFamily (G.induce {x | x ≠ v})) +
        X * faceEnumerator (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v))) := by
  unfold faceEnumerator
  let w (k : ℕ) : Polynomial ℚ := X^k
  change (∑ I ∈ (graphIndependenceFamily G).toFinset, w I.card) = _
  rw [graphIndependence_sum_delete_neighborhood G v w, Finset.mul_sum]
  apply congrArg (_ + ·)
  exact Finset.sum_congr rfl fun I _ => pow_succ' X I.card

/-- The four moments required by the sphere count obey a closed recurrence. -/
theorem graphIndependenceMoments_delete_neighborhood {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) [Fintype {x // x ≠ v}]
    [Fintype (graphOutsideClosedNeighborhood G v)] :
    let P := faceEnumerator (graphIndependenceFamily G)
    let D := faceEnumerator (graphIndependenceFamily (G.induce {x | x ≠ v}))
    let H := faceEnumerator (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v)))
    P.eval 1 = D.eval 1 + H.eval 1 ∧
    P.derivative.eval 1 = D.derivative.eval 1 + H.eval 1 + H.derivative.eval 1 ∧
    P.derivative.derivative.eval 1 =
      D.derivative.derivative.eval 1 + 2 * H.derivative.eval 1 + H.derivative.derivative.eval 1 ∧
    P.derivative.derivative.derivative.eval 1 =
      D.derivative.derivative.derivative.eval 1 + 3 * H.derivative.derivative.eval 1 +
        H.derivative.derivative.derivative.eval 1 := by
  dsimp only
  rw [graphIndependencePolynomial_delete_neighborhood G v]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Polynomial.derivative_mul] <;> ring

/-- The graph recurrence in cardinality form, with both minors actual induced graphs. -/
theorem graphSphereCount_delete_neighborhood {α : Type*} [Fintype α] [LinearOrder α]
    (G : SimpleGraph α) (v : α) [Fintype {x // x ≠ v}]
    [Fintype (graphOutsideClosedNeighborhood G v)] :
    explicitGlobalSphereCount (graphIndependenceFamily G) =
      explicitGlobalSphereCount (graphIndependenceFamily (G.induce {x | x ≠ v})) +
        ∑ I ∈ (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v))).toFinset,
          (I.card.choose 2 + 2 * I.card.choose 3) := by
  rw [explicitGlobalSphereCount_graphIndependenceFamily, explicitGlobalSphereCount_graphIndependenceFamily]
  unfold faceSizeSphereCount
  let w (k : ℕ) := k.choose 3 + (k-1).choose 3
  change (∑ I ∈ (graphIndependenceFamily G).toFinset, w I.card) = _
  rw [graphIndependence_sum_delete_neighborhood G v w]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro I _
  dsimp only [w]
  rw [Nat.add_sub_cancel, Nat.choose_succ_succ' I.card 2]
  change I.card.choose 2 + I.card.choose 3 + I.card.choose 3 = _
  omega

private theorem faceEnumerator_classical {α : Type*} [Fintype α]
    (D : Set (Finset α)) (d : DecidableEq α) :
    @faceEnumerator α d _ D = @faceEnumerator α (Classical.decEq α) _ D := by
  rw [Subsingleton.elim d (Classical.decEq α)]

/-- The same recurrence in terms of derivatives of the independence polynomial. -/
theorem graphSphereCount_delete_neighborhood_derivatives {α : Type*} [Fintype α] [LinearOrder α]
    (G : SimpleGraph α) (v : α) [Fintype {x // x ≠ v}]
    [Fintype (graphOutsideClosedNeighborhood G v)] :
    let H := faceEnumerator (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v)))
    (explicitGlobalSphereCount (graphIndependenceFamily G) : ℚ) =
      (explicitGlobalSphereCount (graphIndependenceFamily (G.induce {x | x ≠ v})) : ℚ) +
        H.derivative.derivative.eval 1 / 2 + H.derivative.derivative.derivative.eval 1 / 3 := by
  dsimp only
  rw [explicitGlobalSphereCount_graphIndependence_eq_polynomial,
    explicitGlobalSphereCount_graphIndependence_eq_polynomial]
  rw [graphIndependencePolynomial_delete_neighborhood G v]
  simp only [faceEnumerator_classical]
  simp [faceSpherePolynomialValue, Polynomial.derivative_mul]; ring

/-- Independent sets containing v are obtained by inserting v outside its closed neighborhood. -/
theorem graphIndependence_sum_contains {α β : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid β] (G : SimpleGraph α) (v : α)
    [Fintype (graphOutsideClosedNeighborhood G v)] (w : ℕ → β) :
    (∑ S ∈ (graphIndependenceFamily G).toFinset.filter (fun S => v ∈ S), w S.card) =
      ∑ I ∈ (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v))).toFinset,
        w (I.card + 1) := by
  let s := graphOutsideClosedNeighborhood G v
  let e := Function.Embedding.subtype (· ∈ s)
  have hv (I : Finset s) : v ∉ I.map e := by
    intro hi
    exact (Finset.map_subtype_subset I hi).1 rfl
  symm
  apply Finset.sum_bij (fun I _ => insert v (I.map e))
  · intro I hI
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, Finset.mem_insert_self ..⟩
    exact (indep_insert_vertex G v (I.map e) (hv I)).mpr
      ⟨Finset.map_subtype_subset I, (indep_map_subtype G s I).mp (Set.mem_toFinset.mp hI)⟩
  · intro I _ J _ h
    have he := congrArg (fun U : Finset α => U.erase v) h
    exact Finset.map_injective e (by simpa only [Finset.erase_insert (hv _)] using he)
  · intro S hS
    obtain ⟨hS, hvS⟩ := Finset.mem_filter.mp hS
    let T := S.erase v
    have hTv : v ∉ T := Finset.notMem_erase _ _
    have hins : insert v T = S := Finset.insert_erase hvS
    have hi : G.IsIndepSet (insert v T : Finset α) := by
      rw [hins]
      exact Set.mem_toFinset.mp hS
    obtain ⟨hsub, hInd⟩ := (indep_insert_vertex G v T hTv).mp hi
    have hmap : (T.subtype (· ∈ s)).map e = T := Finset.subtype_map_of_mem hsub
    refine ⟨T.subtype (· ∈ s), Set.mem_toFinset.mpr
      ((indep_map_subtype G s _).mpr ?_), ?_⟩
    · rwa [hmap]
    · rwa [hmap]
  · intro I _
    rw [Finset.card_insert_of_notMem (hv I), Finset.card_map]

/-- Differentiation marks one occupied vertex. Its coefficient counts are the
sum of the independence enumerators outside each closed neighborhood. -/
theorem graphIndependencePolynomial_derivative {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [∀ v : α, Fintype (graphOutsideClosedNeighborhood G v)] :
    (faceEnumerator (graphIndependenceFamily G)).derivative =
      ∑ v : α, faceEnumerator (graphIndependenceFamily (G.induce (graphOutsideClosedNeighborhood G v))) := by
  let D := (graphIndependenceFamily G).toFinset
  change (∑ S ∈ D, (X : Polynomial ℚ) ^ S.card).derivative = _
  rw [Polynomial.derivative_sum]
  have hw (S : Finset α) : ((X : Polynomial ℚ) ^ S.card).derivative =
      ∑ v : α, if v ∈ S then X ^ (S.card - 1) else 0 := by
    rw [Polynomial.derivative_X_pow, ← Finset.sum_filter]
    have hS : Finset.univ.filter (· ∈ S) = S := by ext; simp
    rw [hS, Finset.sum_const, nsmul_eq_mul]
    simp
  simp_rw [hw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  let w (k : ℕ) : Polynomial ℚ := X ^ (k - 1)
  change (∑ S ∈ (graphIndependenceFamily G).toFinset.filter (fun S => v ∈ S), w S.card) = _
  rw [graphIndependence_sum_contains G v w]
  unfold faceEnumerator
  exact Finset.sum_congr rfl fun I _ => by simp [w]

end DaisyRips
