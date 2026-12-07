/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.RegularLanguageSeries
import DaisyRips.Combinatorics.SphereCountCombinatorics

open Finset
open scoped Classical

namespace DaisyRips

/-- Characteristic words put the coordinates in the same order used for eligible swaps. -/
def supportWordBit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Bool :=
  decide (i ∈ S)

/-- The length-n slice of a binary language, represented by supports. -/
def regularDownsetSlice (L : Language Bool) (n : ℕ) : Set (Finset (Fin n)) :=
  {S | List.ofFn (supportWordBit S) ∈ L}

def bitsSupport {n : ℕ} (f : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => f i = true)

@[simp] theorem bitsSupport_supportWordBit {n : ℕ} (S : Finset (Fin n)) :
    bitsSupport (supportWordBit S) = S := by
  ext i
  simp [bitsSupport, supportWordBit]

@[simp] theorem supportWordBit_bitsSupport {n : ℕ} (f : Fin n → Bool) :
    supportWordBit (bitsSupport f) = f := by
  funext i
  cases h : f i <;> simp [bitsSupport, supportWordBit, h]

theorem ofFn_countP_eq_card {α : Type*} (p : α → Bool) {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).countP p = (Finset.univ.filter fun i => p (f i) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih]
    simp only [Finset.card_filter, Fin.sum_univ_succ, Nat.add_comm]

/-- Words with three marked occupied coordinates. -/
def tripleMarkedLanguage (L : Language Bool) : Language (Bool × Bool) :=
  {w | w.map Prod.fst ∈ L ∧ (∀ a ∈ w, a.2 = true → a.1 = true) ∧
    w.countP Prod.snd = 3}

/-- Words with one marked unoccupied coordinate. -/
def targetMarkedLanguage (L : Language Bool) : Language (Bool × Bool) :=
  {w | w.map Prod.fst ∈ L ∧ (∀ a ∈ w, a.2 = true → a.1 = false) ∧
    w.countP Prod.snd = 1}

private def repairedBit (a : Bool × Bool × Bool) : Bool :=
  if a.2.1 then true else if a.2.2 then false else a.1

/-- A repair marker is on an occupied coordinate after the target, and the repaired word is accepted. -/
def repairMarkedLanguage (L : Language Bool) : Language (Bool × Bool × Bool) :=
  {w | w.map repairedBit ∈ L ∧ (∀ a ∈ w, a.2.2 = true → a.1 = true) ∧
    w.countP (fun a => a.2.2) = 1 ∧
    w.Pairwise (fun a b => ¬(a.2.2 = true ∧ b.2.1 = true))}

/-- A word with one target and k individually marked, independently eligible repairs. -/
def swapMarkedLanguage (L : Language Bool) (k : ℕ) :
    Language (Bool × Bool × (Fin k → Bool)) :=
  {w | w.map (fun a => (a.1, a.2.1)) ∈ targetMarkedLanguage L ∧
    ∀ p : Fin k, w.map (fun a => (a.1, a.2.1, a.2.2 p)) ∈ repairMarkedLanguage L}

/-- Project away the repair marker, retaining words with at least one eligible repair. -/
def repairExistsLanguage (L : Language Bool) : Language (Bool × Bool) :=
  Language.map (fun a => (a.1, a.2.1)) (swapMarkedLanguage L 1)

theorem tripleMarkedLanguage_isRegular {L : Language Bool} (hL : L.IsRegular) :
    (tripleMarkedLanguage L).IsRegular :=
  (regularLanguage_isRegular_preimage Prod.fst hL).inf
    ((regularLanguage_isRegular_all _).inf (regularLanguage_isRegular_countP _ 3))

theorem targetMarkedLanguage_isRegular {L : Language Bool} (hL : L.IsRegular) :
    (targetMarkedLanguage L).IsRegular :=
  (regularLanguage_isRegular_preimage Prod.fst hL).inf
    ((regularLanguage_isRegular_all _).inf (regularLanguage_isRegular_countP _ 1))

theorem repairMarkedLanguage_isRegular {L : Language Bool} (hL : L.IsRegular) :
    (repairMarkedLanguage L).IsRegular :=
  (regularLanguage_isRegular_preimage repairedBit hL).inf
    ((regularLanguage_isRegular_all _).inf
      ((regularLanguage_isRegular_countP _ 1).inf (regularLanguage_isRegular_pairwise _)))

private theorem isRegular_finite_inter {α ι : Type*} [Fintype ι]
    (L : ι → Language α) (hL : ∀ i, (L i).IsRegular) :
    Language.IsRegular ({w | ∀ i, w ∈ L i} : Language α) := by
  have h (s : Finset ι) : Language.IsRegular ({w | ∀ i ∈ s, w ∈ L i} : Language α) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : ({w | ∀ i ∈ (∅ : Finset ι), w ∈ L i} : Language α) =
          {w | ∀ a ∈ w, (fun _ : α => True) a} := by
        ext w
        simp
      rw [he]
      exact regularLanguage_isRegular_all _
    | insert i s hi ih =>
      have he : ({w | ∀ j ∈ insert i s, w ∈ L j} : Language α) =
          L i ⊓ {w | ∀ j ∈ s, w ∈ L j} := by
        ext w
        change (∀ j ∈ insert i s, w ∈ L j) ↔ w ∈ L i ∧ ∀ j ∈ s, w ∈ L j
        simp [Finset.mem_insert, forall_eq_or_imp]
      rw [he]
      exact (hL i).inf ih
  have he : ({w | ∀ i : ι, w ∈ L i} : Language α) =
      {w | ∀ i ∈ Finset.univ, w ∈ L i} := by
    ext w
    simp
  rw [he]
  exact h Finset.univ

theorem swapMarkedLanguage_isRegular {L : Language Bool} (hL : L.IsRegular) (k : ℕ) :
    (swapMarkedLanguage L k).IsRegular :=
  (regularLanguage_isRegular_preimage _ (targetMarkedLanguage_isRegular hL)).inf
    (isRegular_finite_inter _ (fun _ =>
      regularLanguage_isRegular_preimage _ (repairMarkedLanguage_isRegular hL)))

theorem repairExistsLanguage_isRegular {L : Language Bool} (hL : L.IsRegular) :
    (repairExistsLanguage L).IsRegular :=
  regularLanguage_isRegular_map _ (swapMarkedLanguage_isRegular hL 1)

theorem tripleMarkedLanguage_iff (L : Language Bool) {n : ℕ} (S T : Finset (Fin n)) :
    List.ofFn (fun i => (supportWordBit S i, supportWordBit T i)) ∈ tripleMarkedLanguage L ↔
      S ∈ regularDownsetSlice L n ∧ T ∈ S.powersetCard 3 := by
  change _ ∧ _ ∧ _ ↔ _
  rw [List.map_ofFn, List.forall_mem_ofFn_iff, ofFn_countP_eq_card, Finset.mem_powersetCard]
  have hT : (Finset.univ.filter fun i : Fin n => supportWordBit T i = true) = T := by
    ext i
    simp [supportWordBit]
  rw [hT]
  change (List.ofFn (supportWordBit S) ∈ L ∧ _ ∧ _) ↔
    (List.ofFn (supportWordBit S) ∈ L ∧ _ ∧ _)
  simp [supportWordBit, Finset.subset_iff]

theorem targetMarkedLanguage_iff (L : Language Bool) {n : ℕ} (S J : Finset (Fin n)) :
    List.ofFn (fun i => (supportWordBit S i, supportWordBit J i)) ∈ targetMarkedLanguage L ↔
      S ∈ regularDownsetSlice L n ∧ ∃ j, J = {j} ∧ j ∉ S := by
  change _ ∧ _ ∧ _ ↔ _
  rw [List.map_ofFn, List.forall_mem_ofFn_iff, ofFn_countP_eq_card]
  have hJ : (Finset.univ.filter fun i : Fin n => supportWordBit J i = true) = J := by
    ext i
    simp [supportWordBit]
  rw [hJ, Finset.card_eq_one]
  constructor
  · rintro ⟨hS, hn, j, rfl⟩
    refine ⟨hS, j, rfl, ?_⟩
    simpa [supportWordBit] using hn j (by simp [supportWordBit])
  · rintro ⟨hS, j, rfl, hj⟩
    refine ⟨hS, ?_, j, rfl⟩
    intro i hi
    have hij : i = j := by simpa [supportWordBit] using hi
    simpa [supportWordBit, hij] using hj

private theorem repairedWord_eq (L : Language Bool) {n : ℕ} (S : Finset (Fin n)) (j i : Fin n) :
    (List.ofFn (fun x => (supportWordBit S x, supportWordBit {j} x, supportWordBit {i} x))).map
      repairedBit ∈ L ↔ insert j (S.erase i) ∈ regularDownsetSlice L n := by
  have he : (repairedBit ∘ fun x => (supportWordBit S x, supportWordBit {j} x,
      supportWordBit {i} x)) = supportWordBit (insert j (S.erase i)) := by
    funext x
    by_cases hxj : x = j <;> by_cases hxi : x = i <;>
      simp [repairedBit, supportWordBit, hxj, hxi, Finset.mem_erase]
  change _ ↔ List.ofFn _ ∈ L
  rw [List.map_ofFn, he]

theorem repairMarkedLanguage_iff (L : Language Bool) {n : ℕ}
    (S I : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
    List.ofFn (fun x => (supportWordBit S x, supportWordBit {j} x, supportWordBit I x)) ∈
      repairMarkedLanguage L ↔
        ∃ i, I = {i} ∧ i ∈ eligibleSwapIndices (regularDownsetSlice L n) S j := by
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  rw [List.forall_mem_ofFn_iff, ofFn_countP_eq_card, List.pairwise_ofFn]
  have hI : (Finset.univ.filter fun x : Fin n => supportWordBit I x = true) = I := by
    ext x
    simp [supportWordBit]
  rw [hI, Finset.card_eq_one]
  constructor
  · rintro ⟨hL, hpos, ⟨i, rfl⟩, horder⟩
    have hi : i ∈ S := by simpa [supportWordBit] using hpos i (by simp [supportWordBit])
    have hij : j < i := by
      refine lt_of_le_of_ne (le_of_not_gt ?_) (fun he => hj (he ▸ hi))
      intro hlt
      exact horder hlt (by simp [supportWordBit])
    exact ⟨i, rfl, (mem_eligibleSwapIndices _ _ _ _).mpr
      ⟨hi, hij, (repairedWord_eq L S j i).mp hL⟩⟩
  · rintro ⟨i, rfl, hi⟩
    obtain ⟨hiS, hlt, hface⟩ := (mem_eligibleSwapIndices _ _ _ _).mp hi
    refine ⟨(repairedWord_eq L S j i).mpr hface, ?_, ⟨i, rfl⟩, ?_⟩
    · intro x hx
      have hxi : x = i := by simpa [supportWordBit] using hx
      simpa [supportWordBit, hxi] using hiS
    · intro x y hxy hbad
      have hxi : x = i := by simpa [supportWordBit] using hbad.1
      have hyj : y = j := by simpa [supportWordBit] using hbad.2
      exact (lt_asymm hlt) (hxi ▸ hyj ▸ hxy)

theorem swapMarkedLanguage_iff (L : Language Bool) {n k : ℕ}
    (S J : Finset (Fin n)) (I : Fin k → Finset (Fin n)) :
    List.ofFn (fun x => (supportWordBit S x, supportWordBit J x,
      fun p => supportWordBit (I p) x)) ∈ swapMarkedLanguage L k ↔
      S ∈ regularDownsetSlice L n ∧
        ∃ j, J = {j} ∧ j ∉ S ∧
          ∀ p, ∃ i, I p = {i} ∧ i ∈ eligibleSwapIndices (regularDownsetSlice L n) S j := by
  change _ ∧ _ ↔ _
  simp only [List.map_ofFn, Function.comp_def, targetMarkedLanguage_iff]
  constructor
  · rintro ⟨⟨hS, j, rfl, hj⟩, hI⟩
    exact ⟨hS, j, rfl, hj, fun p => (repairMarkedLanguage_iff L S (I p) j hj).mp (hI p)⟩
  · rintro ⟨hS, j, rfl, hj, hI⟩
    exact ⟨⟨hS, j, rfl, hj⟩, fun p => (repairMarkedLanguage_iff L S (I p) j hj).mpr (hI p)⟩

end DaisyRips
