/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.MatrixGeneratingSeries
import Mathlib.Computability.NFA
import Mathlib.Data.List.OfFn

open Finset Matrix Polynomial
open scoped Classical

namespace DaisyRips

/-- Count accepted words with positions indexed by Fin n. -/
noncomputable def languageLengthCount {α : Type*} [Fintype α] (L : Language α) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin n → α => List.ofFn f ∈ L)).card

private noncomputable def dfaCountVector {α σ : Type*} [Fintype α] (M : DFA α σ) (n : ℕ) :
    σ → ℚ :=
  fun q => languageLengthCount (M.acceptsFrom q) n

private noncomputable def dfaLetterMatrix {α σ : Type*} [Fintype α] (M : DFA α σ) :
    Matrix σ σ ℚ :=
  Matrix.of fun q r => (Finset.univ.filter (fun a : α => M.step q a = r)).card

private theorem dfaCountVector_succ {α σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) (n : ℕ) : dfaCountVector M (n + 1) = dfaLetterMatrix M *ᵥ dfaCountVector M n := by
  funext q
  have hcount : languageLengthCount (M.acceptsFrom q) (n + 1) =
      ∑ a : α, languageLengthCount (M.acceptsFrom (M.step q a)) n := by
    simp only [languageLengthCount, Finset.card_filter]
    rw [← Fintype.sum_prod_type' (fun (a : α) (v : Fin n → α) =>
      if List.ofFn v ∈ M.acceptsFrom (M.step q a) then (1 : ℕ) else 0)]
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
    apply Fintype.sum_equiv e.symm
    intro w
    rw [← e.apply_symm_apply w]
    cases e.symm w with
    | mk a v => simp [e, DFA.mem_acceptsFrom]
  rw [dfaCountVector, hcount, Nat.cast_sum]
  simp only [Matrix.mulVec, dotProduct, dfaLetterMatrix, Matrix.of_apply, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul, dfaCountVector]

/-- Every regular language on a finite alphabet has a rational length series,
with a polynomial denominator whose constant coefficient is one. -/
theorem regularLanguage_lengthSeries_mul_polynomial {α : Type*} [Fintype α]
    {L : Language α} (hL : L.IsRegular) :
    ∃ D P : Polynomial ℚ, D.eval 0 = 1 ∧
      (D : PowerSeries ℚ) * PowerSeries.mk (fun n => (languageLengthCount L n : ℚ)) = P := by
  obtain ⟨σ, hf, M, rfl⟩ := hL
  let : Fintype σ := hf
  let A := dfaLetterMatrix M
  let s := dfaCountVector M 0
  let c : σ → ℚ := fun q => if q = M.start then 1 else 0
  have hpow (n : ℕ) : dfaCountVector M n = A ^ n *ᵥ s := by
    induction n with
    | zero => simp [s]
    | succ n ih => rw [dfaCountVector_succ, ih, pow_succ', ← Matrix.mulVec_mulVec]
  have hseq (n : ℕ) : (languageLengthCount M.accepts n : ℚ) = c ⬝ᵥ (A ^ n *ᵥ s) := by
    rw [← hpow]
    simp [dotProduct, c, ite_mul, dfaCountVector, DFA.accepts]
  refine ⟨(transitionResolvent A).det,
    (C ∘ c) ⬝ᵥ ((transitionResolvent A).adjugate *ᵥ (C ∘ s)),
    transitionResolvent_det_eval_zero A, ?_⟩
  simp_rw [hseq]
  exact transitionOutputSeries_mul_det A c s

theorem regularLanguage_isRegular_preimage {α β : Type*} (f : α → β) {L : Language β}
    (hL : L.IsRegular) : Language.IsRegular (List.map f ⁻¹' L : Language α) := by
  obtain ⟨σ, hf, M, rfl⟩ := hL
  exact ⟨σ, hf, M.comap f, M.accepts_comap f⟩

private def projectedDFA {α β σ : Type*} (M : DFA α σ) (f : α → β) : NFA β σ where
  start := {M.start}
  accept := M.accept
  step q b := {r | ∃ a, f a = b ∧ M.step q a = r}

private theorem projectedDFA_evalFrom {α β σ : Type*} (M : DFA α σ) (f : α → β)
    (w : List β) (S : Set σ) (r : σ) :
    r ∈ (projectedDFA M f).evalFrom S w ↔
      ∃ v, List.map f v = w ∧ ∃ q ∈ S, M.evalFrom q v = r := by
  induction w generalizing S with
  | nil => simp
  | cons b w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨v, hv, t, ht, htr⟩
      obtain ⟨q, hq, a, ha, rfl⟩ := (NFA.mem_stepSet.mp ht)
      exact ⟨a :: v, by simp [ha, hv], q, hq, htr⟩
    · rintro ⟨v, hv, q, hq, hqr⟩
      cases v with
      | nil => simp at hv
      | cons a v =>
        obtain ⟨ha, hv⟩ := List.cons.inj hv
        refine ⟨v, hv, M.step q a, NFA.mem_stepSet.mpr ⟨q, hq, ?_⟩, hqr⟩
        exact ⟨a, ha, rfl⟩

/-- Letter projection preserves regularity. Subset construction counts each
projected word once even when it has several accepted lifts. -/
theorem regularLanguage_isRegular_map {α β : Type*} (f : α → β) {L : Language α}
    (hL : L.IsRegular) : (Language.map f L).IsRegular := by
  obtain ⟨σ, hf, M, rfl⟩ := hL
  let : Fintype σ := hf
  refine ⟨Set σ, inferInstance, (projectedDFA M f).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext w
  rw [NFA.mem_accepts]
  change (∃ r ∈ M.accept, r ∈ (projectedDFA M f).evalFrom {M.start} w) ↔ _
  simp only [projectedDFA_evalFrom, Set.mem_singleton_iff, exists_eq_left]
  change (∃ r ∈ M.accept, ∃ v, List.map f v = w ∧ M.eval v = r) ↔
    ∃ v ∈ M.accepts, List.map f v = w
  constructor
  · rintro ⟨r, hr, v, hv, rfl⟩
    exact ⟨v, hr, hv⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨M.eval v, hv, v, rfl, rfl⟩

theorem regularLanguage_isRegular_all {α : Type*} (p : α → Prop) :
    Language.IsRegular ({w | ∀ a ∈ w, p a} : Language α) := by
  let M : DFA α Bool :=
    ⟨fun q a => q && decide (p a), true, {true}⟩
  refine ⟨Bool, inferInstance, M, ?_⟩
  have he (w : List α) (q : Bool) :
      M.evalFrom q w = true ↔ q = true ∧ ∀ a ∈ w, p a := by
    induction w generalizing q with
    | nil => simp
    | cons a w ih => simp [ih, M, and_assoc]
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change M.evalFrom true w = true ↔ ∀ a ∈ w, p a
  simpa only [true_and] using he w true

theorem regularLanguage_isRegular_countP {α : Type*} (p : α → Bool) (k : ℕ) :
    Language.IsRegular ({w | w.countP p = k} : Language α) := by
  let M : DFA α (Fin (k + 2)) :=
    ⟨fun q a => ⟨min (k + 1) (q.val + if p a then 1 else 0), by omega⟩, 0,
      {q | q.val = k}⟩
  have he (w : List α) : (M.eval w).val = min (k + 1) (w.countP p) := by
    induction w using List.reverseRecOn with
    | nil => simp [M]
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, List.countP_append, List.countP_cons, List.countP_nil]
      change min (k + 1) ((M.eval w).val + (if p a then 1 else 0)) = _
      rw [ih]
      split <;> omega
  refine ⟨Fin (k + 2), inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts]
  change (M.eval w).val = k ↔ w.countP p = k
  rw [he]
  omega

theorem regularLanguage_isRegular_pairwise {α : Type*} [Fintype α] (R : α → α → Prop) :
    Language.IsRegular ({w | w.Pairwise R} : Language α) := by
  let M : DFA α (Set α × Bool) :=
    ⟨fun q a => (insert a q.1, q.2 && decide (∀ b ∈ q.1, R b a)), (∅, true),
      {q | q.2 = true}⟩
  have he (w : List α) : (M.eval w).1 = {a | a ∈ w} ∧
      ((M.eval w).2 = true ↔ w.Pairwise R) := by
    induction w using List.reverseRecOn with
    | nil => simp [M]
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton]
      change insert a (M.eval w).1 = _ ∧
        (((M.eval w).2 && decide (∀ b ∈ (M.eval w).1, R b a)) = true ↔ _)
      rw [ih.1]
      constructor
      · ext b
        simp [or_comm]
      · simp [List.pairwise_append, ih.2]
  apply Language.isRegular_iff.mpr
  refine ⟨Set α × Bool, inferInstance, M, ?_⟩
  ext w
  exact (he w).2

end DaisyRips
