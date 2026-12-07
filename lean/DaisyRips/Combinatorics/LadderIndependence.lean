/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.BinaryWordEnumerators
import DaisyRips.Topology.PolynomialModels
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.List.Chain
import Mathlib.Order.Prod.Lex.Basic

open Polynomial Finset SimpleGraph
open scoped Classical

namespace DaisyRips

/-- The box product of the path with a single edge.
The lexicographic labeling supplies the order for the sphere count. -/
def ladderGraph (n : ℕ) : SimpleGraph (Lex (Fin n × Bool)) :=
  SimpleGraph.pathGraph n □ (⊤ : SimpleGraph Bool)

private theorem ladder_adj {n : ℕ} (i j : Fin n) (b c : Bool) :
    (ladderGraph n).Adj (toLex (i,b)) (toLex (j,c)) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ b = c ∨ b ≠ c ∧ i = j := by
  change (SimpleGraph.pathGraph n □ (⊤ : SimpleGraph Bool)).Adj (i,b) (j,c) ↔ _
  simp [pathGraph_adj]

private def rungTransition (p q : Option Bool) : Prop :=
  ∀ b, ¬ (p = some b ∧ q = some b)

private def rungLanguage (p : Option Bool) : Language (Option Bool) :=
  {w | (p :: w).IsChain rungTransition}

private noncomputable def rungEnumerator (p : Option Bool) (n : ℕ) : Polynomial ℚ :=
  markedWordEnumerator Option.isSome (rungLanguage p) n

private theorem rungLanguage_cons (p a : Option Bool) :
    ({w | a :: w ∈ rungLanguage p} : Language (Option Bool)) =
      if rungTransition p a then rungLanguage a else 0 := by
  ext w
  change (p :: a :: w).IsChain rungTransition ↔ _
  rw [List.isChain_cons_cons]
  by_cases h : rungTransition p a
  · simp only [h, ite_true, true_and]
    rfl
  · simp only [h, ite_false, false_and]
    exact ⟨False.elim, Language.notMem_zero w⟩

private theorem rungEnumerator_zero (p : Option Bool) : rungEnumerator p 0 = 1 := by
  rw [rungEnumerator, markedWordEnumerator_zero]
  have h : [] ∈ rungLanguage p := List.IsChain.singleton p
  rw [ite_eq_left h]

private theorem rungEnumerator_succ (p : Option Bool) (n : ℕ) :
    rungEnumerator p (n + 1) =
      ∑ a : Option Bool, if rungTransition p a then
        (if a.isSome then X else 1) * rungEnumerator a n else 0 := by
  unfold rungEnumerator
  rw [markedWordEnumerator_succ]
  apply Finset.sum_congr rfl
  intro a _
  rw [rungLanguage_cons]
  by_cases h : rungTransition p a <;>
    simp only [h, ite_true, ite_false, markedWordEnumerator_empty, mul_zero]

private theorem rungEnumerator_none_succ (n : ℕ) :
    rungEnumerator none (n + 1) =
      rungEnumerator none n + X * rungEnumerator (some true) n +
        X * rungEnumerator (some false) n := by
  rw [rungEnumerator_succ, Fintype.sum_option, Fintype.sum_bool]
  simp [rungTransition]
  ring

private theorem rungEnumerator_some_succ (b : Bool) (n : ℕ) :
    rungEnumerator (some b) (n + 1) =
      rungEnumerator none n + X * rungEnumerator (some (!b)) n := by
  rw [rungEnumerator_succ, Fintype.sum_option, Fintype.sum_bool]
  cases b <;> simp [rungTransition]

private def rungSupport {n : ℕ} (f : Fin n → Option Bool) : Finset (Lex (Fin n × Bool)) :=
  Finset.univ.filter (fun v => f (ofLex v).1 = some (ofLex v).2)

private theorem mem_rungSupport {n : ℕ} (f : Fin n → Option Bool) (i : Fin n) (b : Bool) :
    toLex (i, b) ∈ rungSupport f ↔ f i = some b := by
  simp [rungSupport]

private theorem rungSupport_injective (n : ℕ) : Function.Injective (@rungSupport n) := by
  intro f g h
  funext i
  have he (b : Bool) : f i = some b ↔ g i = some b := by
    rw [← mem_rungSupport f, ← mem_rungSupport g, h]
  cases hf : f i with
  | some b => exact ((he b).mp hf).symm
  | none =>
    cases hg : g i with
    | none => rfl
    | some b => simp [hf, hg] at he

private theorem rungSupport_card {n : ℕ} (f : Fin n → Option Bool) :
    (rungSupport f).card = (List.ofFn f).countP Option.isSome := by
  rw [ofFn_countP_eq_card, rungSupport, Finset.card_filter, Finset.card_filter]
  let g (v : Fin n × Bool) : ℕ := if f v.1 = some v.2 then 1 else 0
  change (∑ v : Lex (Fin n × Bool), (g ∘ ofLex) v) = _
  rw [← Fintype.sum_equiv (toLex : (Fin n × Bool) ≃ _) g (g ∘ ofLex)
    (fun v => by simp)]
  rw [Fintype.sum_prod_type g]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases hf : f i with
  | none => simp [g, hf]
  | some b => cases b <;> simp [g, hf]

private theorem rungLanguage_none_iff {n : ℕ} (f : Fin n → Option Bool) :
    List.ofFn f ∈ rungLanguage none ↔
      ∀ i j : Fin n, i.val + 1 = j.val → rungTransition (f i) (f j) := by
  change (none :: List.ofFn f).IsChain rungTransition ↔ _
  rw [List.isChain_cons]
  have he : ∀ y ∈ (List.ofFn f).head?, rungTransition none y := by
    simp [rungTransition]
  rw [and_iff_right he, List.isChain_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h i j hij
    simpa [hij] using h i.val (hij ▸ j.isLt)
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i+1, hi⟩ rfl

private theorem rungSupport_indep_iff {n : ℕ} (f : Fin n → Option Bool) :
    rungSupport f ∈ graphIndependenceFamily (ladderGraph n) ↔
      List.ofFn f ∈ rungLanguage none := by
  rw [rungLanguage_none_iff]
  constructor
  · intro h i j hij b hbad
    have hne : toLex (i, b) ≠ toLex (j, b) := by
      intro he
      have hh : i = j := (Prod.mk.inj (toLex.injective he)).1
      subst j
      omega
    exact h ((mem_rungSupport f _ _).mpr hbad.1) ((mem_rungSupport f _ _).mpr hbad.2) hne
      ((ladder_adj i j b b).mpr (Or.inl ⟨Or.inl hij, rfl⟩))
  · intro h x hx y hy _ hadj
    obtain ⟨⟨i,b⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨j,c⟩, rfl⟩ := toLex.surjective y
    have hfi := (mem_rungSupport f i b).mp hx
    have hfj := (mem_rungSupport f j c).mp hy
    rcases (ladder_adj i j b c).mp hadj with ⟨hij | hji, rfl⟩ | ⟨hbc, rfl⟩
    · exact h i j hij b ⟨hfi, hfj⟩
    · exact h j i hji b ⟨hfj, hfi⟩
    · exact hbc (Option.some.inj (hfi.symm.trans hfj))

private theorem exists_rungSupport_of_indep {n : ℕ} {S : Finset (Lex (Fin n × Bool))}
    (hS : S ∈ graphIndependenceFamily (ladderGraph n)) :
    ∃ f : Fin n → Option Bool, rungSupport f = S := by
  let f (i : Fin n) := if toLex (i, false) ∈ S then some false else
    if toLex (i, true) ∈ S then some true else none
  refine ⟨f, ?_⟩
  ext v
  obtain ⟨⟨i,b⟩, rfl⟩ := toLex.surjective v
  rw [mem_rungSupport]
  have he : toLex (i, false) ∈ S → toLex (i, true) ∉ S := by
    intro hf ht
    exact hS hf ht (by simp) ((ladder_adj i i false true).mpr (Or.inr ⟨by decide, rfl⟩))
  cases b with
  | false => by_cases hf : toLex (i, false) ∈ S <;> simp [f, hf]
  | true => by_cases hf : toLex (i, false) ∈ S <;> simp [f, hf, he]

private theorem ladderEnumerator_eq_rungEnumerator (n : ℕ) :
    faceEnumerator (graphIndependenceFamily (ladderGraph n)) = rungEnumerator none n := by
  rw [rungEnumerator, markedWordEnumerator, ← Finset.sum_filter, faceEnumerator]
  symm
  apply Finset.sum_bij (fun f _ => rungSupport f)
  · intro f hf
    exact Set.mem_toFinset.mpr ((rungSupport_indep_iff f).mpr (Finset.mem_filter.mp hf).2)
  · intro f _ g _ he
    exact rungSupport_injective n he
  · intro S hS
    obtain ⟨f, rfl⟩ := exists_rungSupport_of_indep (Set.mem_toFinset.mp hS)
    exact ⟨f, Finset.mem_filter.mpr ⟨by simp, (rungSupport_indep_iff f).mp (Set.mem_toFinset.mp hS)⟩, rfl⟩
  · intro f _
    rw [rungSupport_card]

theorem ladderEnumerator_initial :
    faceEnumerator (graphIndependenceFamily (ladderGraph 0)) = 1 ∧
      faceEnumerator (graphIndependenceFamily (ladderGraph 1)) = 1 + 2 * X := by
  simp only [ladderEnumerator_eq_rungEnumerator]
  refine ⟨rungEnumerator_zero _, ?_⟩
  change rungEnumerator none (0 + 1) = _
  rw [rungEnumerator_none_succ]
  simp only [rungEnumerator_zero, mul_one]
  ring

/-- Combining the empty-rung and occupied-rung states gives the order-two recurrence. -/
theorem ladderEnumerator_recurrence (n : ℕ) :
    faceEnumerator (graphIndependenceFamily (ladderGraph (n + 2))) =
      (1 + X) * faceEnumerator (graphIndependenceFamily (ladderGraph (n + 1))) +
        X * faceEnumerator (graphIndependenceFamily (ladderGraph n)) := by
  simp only [ladderEnumerator_eq_rungEnumerator]
  rw [rungEnumerator_none_succ (n + 1), rungEnumerator_some_succ, rungEnumerator_some_succ,
    rungEnumerator_none_succ n]
  simp only [Bool.not_true, Bool.not_false]
  ring

end DaisyRips
