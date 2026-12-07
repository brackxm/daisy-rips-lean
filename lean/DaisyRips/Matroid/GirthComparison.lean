/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CircuitCounting
import DaisyRips.Matroid.DualRank

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Every dependent extension belongs to the fiber of its marked circuit. -/
theorem matroidInGroundIllegalPairs_card_eq_circuit_sum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) :
    (matroidInGroundIllegalPairs M).card =
      ∑ C ∈ matroidCircuitFinsets M, C.card * matroidCircuitContractionCount M C := by
  have hf := Finset.card_eq_sum_card_fiberwise (f := matroidCircuitTag M)
    (fun p hp => matroidCircuitTag_mem M p hp)
  rw [hf]
  calc
    _ = ∑ p ∈ matroidMarkedCircuitPairs M, matroidCircuitContractionCount M p.1 := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hC, hj⟩ := (mem_matroidMarkedCircuitPairs M p.1 p.2).mp hp
      exact matroidCircuitTagFiber_card M p.1 p.2 hC hj
    _ = _ := by
      rw [sum_matroidMarkedCircuitPairs M (fun C _ => matroidCircuitContractionCount M C)]
      simp

private theorem legalInsertionPairs_card_eq_marked {α : Type*}
    [Fintype α] [LinearOrder α] {D : Set (Finset α)} (hD : DownClosed D) :
    (legalInsertionPairs D).card = (markedFacePairs D).card := by
  refine Finset.card_bij' (fun p _ => (insert p.2 p.1, p.2))
    (fun p _ => (p.1.erase p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (mem_legalInsertionPairs D p.1 p.2).mp hp
    exact (mem_markedFacePairs D _ _).mpr ⟨h.2.2, Finset.mem_insert_self _ _⟩
  · intro p hp
    have h := (mem_markedFacePairs D p.1 p.2).mp hp
    exact (mem_legalInsertionPairs D _ _).mpr
      ⟨hD h.1 (Finset.erase_subset _ _), by simp,
        by simpa only [Finset.insert_erase h.2] using h.1⟩
  · intro p hp
    have h := (mem_legalInsertionPairs D p.1 p.2).mp hp
    exact Prod.ext (by simp [h.2.1]) rfl
  · intro p hp
    have h := (mem_markedFacePairs D p.1 p.2).mp hp
    exact Prod.ext (Finset.insert_erase h.2) rfl

/-- A legal extension is an independent set with one of its elements marked. -/
theorem matroidInGroundIllegalPairs_card_eq_sum {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) :
    ((matroidInGroundIllegalPairs M).card : ℚ) =
      ∑ I ∈ (matroidIndependenceFamily M).toFinset,
        ((M.E.toFinset.card : ℚ) - 2 * I.card) := by
  let D := matroidIndependenceFamily M
  let O := (D.toFinset ×ˢ M.E.toFinset).filter (fun p => p.2 ∉ p.1)
  let P := fun p : Finset α × α => insert p.2 p.1 ∈ D
  have hO : O.card = ∑ I ∈ D.toFinset, (M.E.toFinset.card - I.card) := by
    simp only [O, Finset.card_eq_sum_ones O, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro I hI
    have hi : I ⊆ M.E.toFinset := by
      have hind : I ∈ D := Set.mem_toFinset.mp hI
      change M.Indep (I : Set α) at hind
      simpa using hind.subset_ground
    rw [← Finset.sum_filter, ← Finset.sdiff_eq_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_sdiff_of_subset hi]
    rfl
  have hgood : O.filter P = legalInsertionPairs D := by
    ext ⟨I,e⟩
    simp only [O, P, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
      mem_legalInsertionPairs, D, mem_matroidIndependenceFamily, Finset.coe_insert]
    constructor
    · tauto
    · rintro ⟨hI, he, hi⟩
      exact ⟨⟨⟨hI, hi.subset_ground (Set.mem_insert _ _)⟩, he⟩, hi⟩
  have hbad : O.filter (fun p => ¬ P p) = matroidInGroundIllegalPairs M := by
    ext ⟨I,e⟩
    simp only [O, P, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
      D, mem_matroidIndependenceFamily, mem_matroidInGroundIllegalPairs, Finset.coe_insert]
    tauto
  have hmarked : (markedFacePairs D).card = ∑ I ∈ D.toFinset, I.card := by
    rw [Finset.card_eq_sum_ones (markedFacePairs D), sum_markedFacePairs D (fun _ _ => 1)]
    simp
  have h := Finset.card_filter_add_card_filter_not (s := O) P
  rw [hgood, hbad, legalInsertionPairs_card_eq_marked (matroidIndependenceFamily_downClosed M),
    hmarked, hO] at h
  have hq := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at hq
  simp only [D] at hq
  have hn (I : Finset α) (hI : I ∈ (matroidIndependenceFamily M).toFinset) :
      I.card ≤ M.E.toFinset.card := by
    have hi : I ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hI
    change M.Indep (I : Set α) at hi
    exact Finset.card_le_card (by simpa using hi.subset_ground)
  have he : (∑ I ∈ (matroidIndependenceFamily M).toFinset,
      ((M.E.toFinset.card - I.card : ℕ) : ℚ)) =
      ∑ I ∈ (matroidIndependenceFamily M).toFinset, ((M.E.toFinset.card : ℚ) - I.card) :=
    Finset.sum_congr rfl (fun _ hI => Nat.cast_sub (hn _ hI))
  rw [he, Finset.sum_sub_distrib] at hq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Counting independent predecessors of size `k`, a legal insertion
corresponds to a size-`k+1` independent set with a marked element. -/
theorem matroidInGroundIllegalPairs_layer_card {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (k : ℕ) :
    ((matroidInGroundIllegalPairs M).filter (fun p => p.1.card = k)).card =
      (M.E.toFinset.card - k) * matroidIndependentLayerCount M k -
        (k + 1) * matroidIndependentLayerCount M (k + 1) := by
  let E := M.E.toFinset
  let L := matroidIndependentLayerFinsets M k
  let L' := matroidIndependentLayerFinsets M (k + 1)
  let O := (L ×ˢ E).filter (fun p => p.2 ∉ p.1)
  let P := fun p : Finset α × α => M.Indep (insert p.2 (p.1 : Set α))
  let B := (L' ×ˢ (Finset.univ : Finset α)).filter (fun p => p.2 ∈ p.1)
  have hO : O.card = L.card * (E.card - k) := by
    simp only [O, Finset.card_eq_sum_ones O, Finset.sum_filter, Finset.sum_product]
    calc
      _ = ∑ _ ∈ L, (E.card - k) := by
        apply Finset.sum_congr rfl
        intro I hI
        obtain ⟨hind, hcard⟩ := (mem_matroidIndependentLayerFinsets M k I).mp hI
        have hsub : I ⊆ E := by simpa [E] using hind.subset_ground
        rw [← Finset.sum_filter, ← Finset.sdiff_eq_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one, Finset.card_sdiff_of_subset hsub, hcard]
        rfl
      _ = _ := by simp
  have hB : B.card = L'.card * (k + 1) := by
    simp only [B, Finset.card_eq_sum_ones B, Finset.sum_filter, Finset.sum_product]
    calc
      _ = ∑ _ ∈ L', (k + 1) := by
        apply Finset.sum_congr rfl
        intro I hI
        have hfilter : Finset.univ.filter (fun e => e ∈ I) = I := by ext e; simp
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ((mem_matroidIndependentLayerFinsets M (k + 1) I).mp hI).2]
        rfl
      _ = _ := by simp
  have hgood : (O.filter P).card = B.card := by
    have good_mem (I : Finset α) (e : α) :
        (I,e) ∈ O.filter P ↔ I ∈ L ∧ e ∈ E ∧ e ∉ I ∧ P (I,e) := by
      simp only [O, Finset.mem_filter, Finset.mem_product, and_assoc]
    have marked_mem (J : Finset α) (e : α) : (J,e) ∈ B ↔ J ∈ L' ∧ e ∈ J := by
      simp [B]
    refine Finset.card_bij' (fun p _ => (insert p.2 p.1, p.2))
      (fun p _ => (p.1.erase p.2, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨I,e⟩ hp
      obtain ⟨hI, _, he, hind⟩ := (good_mem I e).mp hp
      refine (marked_mem _ _).mpr ⟨(mem_matroidIndependentLayerFinsets M _ _).mpr ?_, by simp⟩
      exact ⟨by simpa only [P, Finset.coe_insert] using hind,
        by rw [Finset.card_insert_of_notMem he, ((mem_matroidIndependentLayerFinsets M k I).mp hI).2]⟩
    · rintro ⟨J,e⟩ hp
      obtain ⟨hJ,he⟩ := (marked_mem J e).mp hp
      obtain ⟨hind,hcard⟩ := (mem_matroidIndependentLayerFinsets M _ _).mp hJ
      refine (good_mem _ _).mpr ⟨(mem_matroidIndependentLayerFinsets M _ _).mpr ?_, ?_, by simp, ?_⟩
      · exact ⟨hind.subset (by simp),
          by rw [Finset.card_erase_of_mem he, hcard, Nat.add_sub_cancel]⟩
      · exact Set.mem_toFinset.mpr (hind.subset_ground he)
      · simpa only [P, ← Finset.coe_insert, Finset.insert_erase he] using hind
    · rintro ⟨I,e⟩ hp
      exact Prod.ext (by simp [((good_mem I e).mp hp).2.2.1]) rfl
    · rintro ⟨J,e⟩ hp
      exact Prod.ext (Finset.insert_erase ((marked_mem J e).mp hp).2) rfl
  have hbad : O.filter (fun p => ¬ P p) =
      (matroidInGroundIllegalPairs M).filter (fun p => p.1.card = k) := by
    ext ⟨I,e⟩
    simp only [O, P, L, E, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset,
      mem_matroidIndependentLayerFinsets, mem_matroidInGroundIllegalPairs]
    tauto
  have h := Finset.card_filter_add_card_filter_not (s := O) P
  rw [hgood, hbad, hB, hO] at h
  unfold matroidIndependentLayerCount
  rw [mul_comm (E.card - k), mul_comm (k + 1)]
  exact Nat.eq_sub_of_add_eq' h

/-- The contribution per marked element of a circuit of size `s`. -/
def matroidCircuitInsertionCharge (s : ℕ) : ℚ :=
  ((s-1).choose 3 : ℚ) / s

private theorem choose_three_cast (k : ℕ) :
    (k.choose 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  have hd : (k.descFactorial 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    cases k with
    | zero => norm_num [Nat.descFactorial]
    | succ k =>
      cases k with
      | zero => norm_num [Nat.descFactorial]
      | succ k =>
        simp only [Nat.descFactorial, Nat.add_sub_cancel, Nat.sub_zero, mul_one,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSubDiff]
        ring
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
  norm_num only [Nat.cast_mul, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat] at h
  rw [hd] at h
  linarith

private theorem matroidCircuitInsertionCharge_factor (s : ℕ) (hs : 4 ≤ s) :
    matroidCircuitInsertionCharge s =
      (1 - 1 / (s : ℚ)) * ((s : ℚ) - 2) * ((s : ℚ) - 3) / 6 := by
  rw [matroidCircuitInsertionCharge, choose_three_cast,
    Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
  have h : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  field_simp
  ring

/-- The exact gain when the circuit size increases by one. -/
theorem matroidCircuitInsertionCharge_succ_sub (s : ℕ) (hs : 4 ≤ s) :
    matroidCircuitInsertionCharge (s + 1) - matroidCircuitInsertionCharge s =
      ((s : ℚ) - 1) * ((s : ℚ) - 2) * (2 * (s : ℚ) + 3) /
        (6 * (s : ℚ) * ((s : ℚ) + 1)) := by
  rw [matroidCircuitInsertionCharge_factor _ (by omega), matroidCircuitInsertionCharge_factor s hs]
  push_cast
  have h : (0 : ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  field_simp [h.ne', (show (s : ℚ) + 1 ≠ 0 by positivity)]
  ring

/-- At sizes at least four, increasing the circuit size strictly increases its charge. -/
theorem matroidCircuitInsertionCharge_strictMonoOn :
    StrictMonoOn matroidCircuitInsertionCharge (Set.Ici 4) := by
  have hstep (s : ℕ) (hs : 4 ≤ s) :
      matroidCircuitInsertionCharge s < matroidCircuitInsertionCharge (s + 1) := by
    apply sub_pos.mp
    rw [matroidCircuitInsertionCharge_succ_sub s hs]
    have hs' : (4 : ℚ) ≤ s := by exact_mod_cast hs
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
  have hmono : StrictMono (fun s : ℕ => matroidCircuitInsertionCharge (s + 4)) :=
    strictMono_nat_of_lt_succ fun s => by simpa [Nat.add_right_comm] using hstep (s + 4) (by omega)
  intro g hg s hs hgs
  change 4 ≤ g at hg
  change 4 ≤ s at hs
  have h := hmono (show g - 4 < s - 4 by omega)
  simpa only [Nat.sub_add_cancel hg, Nat.sub_add_cancel hs] using h

theorem matroidCircuitInsertionCharge_le {g s : ℕ} (hg : 4 ≤ g) (hs : g ≤ s) :
    matroidCircuitInsertionCharge g ≤ matroidCircuitInsertionCharge s :=
  matroidCircuitInsertionCharge_strictMonoOn.monotoneOn hg (hg.trans hs) hs

/-- The order-independent correction is recovered by charging each dependent
extension according to the size of its fundamental circuit. -/
theorem matroidIllegalWeighted_eq_circuitInsertionCharges {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) :
    (illegalInsertionWeightedCount (matroidIndependenceFamily M) : ℚ) =
      ∑ p ∈ matroidInGroundIllegalPairs M,
        matroidCircuitInsertionCharge (matroidCircuitTag M p).1.card := by
  rw [matroidIllegalWeighted_eq_circuitContractions]
  push_cast
  rw [← Finset.sum_fiberwise_of_maps_to' (matroidCircuitTag_mem M)
    (fun q => matroidCircuitInsertionCharge q.1.card)]
  have hf (q : Finset α × α) (hq : q ∈ matroidMarkedCircuitPairs M) :
      (∑ p ∈ (matroidInGroundIllegalPairs M).filter (fun p => matroidCircuitTag M p = q),
        matroidCircuitInsertionCharge q.1.card) =
        (matroidCircuitContractionCount M q.1 : ℚ) * matroidCircuitInsertionCharge q.1.card := by
    obtain ⟨hC, he⟩ := (mem_matroidMarkedCircuitPairs M q.1 q.2).mp hq
    change (∑ p ∈ matroidCircuitTagFiber M q.1 q.2, matroidCircuitInsertionCharge q.1.card) = _
    rw [Finset.sum_const, nsmul_eq_mul, matroidCircuitTagFiber_card M q.1 q.2 hC he]
  rw [Finset.sum_congr rfl hf]
  simp only [matroidMarkedCircuitPairs, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro C hC
  rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ C) = C by ext e; simp,
    Finset.sum_const, nsmul_eq_mul]
  have hne : (C.card : ℚ) ≠ 0 := by
    have hc := ((mem_matroidCircuitFinsets M C).mp hC).nonempty
    exact_mod_cast Finset.card_ne_zero.mpr (by simpa using hc)
  rw [matroidCircuitInsertionCharge, mul_left_comm, mul_div_cancel₀ _ hne]
  exact mul_comm _ _

private theorem sum_independent_layers {α : Type*} [Fintype α]
    (M : Matroid α) (f : ℕ → ℚ) :
    (∑ I ∈ (matroidIndependenceFamily M).toFinset, f I.card) =
      ∑ k ∈ Finset.range (M.E.toFinset.card + 1), (matroidIndependentLayerCount M k : ℚ) * f k := by
  have hm : (↑(matroidIndependenceFamily M).toFinset : Set (Finset α)).MapsTo
      Finset.card (Finset.range (M.E.toFinset.card + 1)) := by
    intro I hI
    have hi : I ∈ matroidIndependenceFamily M := Set.mem_toFinset.mp hI
    change M.Indep (I : Set α) at hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.card_le_card (by simpa using hi.subset_ground)))
  rw [← Finset.sum_fiberwise_of_maps_to' hm f]
  simp [matroidIndependentLayerCount, matroidIndependentLayerFinsets, nsmul_eq_mul]

/-- The coefficient of the size layer after charging every dependent
extension at the girth rate. -/
def matroidGirthLayerWeight (n g k : ℕ) : ℚ :=
  (k.choose 3 : ℚ) + ((k-1).choose 3 : ℚ) +
    matroidCircuitInsertionCharge g * ((n : ℚ) - 2 * k)

theorem matroidGirthLayerWeight_pos {n g k : ℕ} (hg : 4 ≤ g)
    (hk : g-1 ≤ k) (hkn : k ≤ n) : 0 < matroidGirthLayerWeight n g k := by
  have hgQ : (4 : ℚ) ≤ g := by exact_mod_cast hg
  have hkQ₀ : ((g-1 : ℕ) : ℚ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_sub (show 1 ≤ g by omega), Nat.cast_one] at hkQ₀
  have hknQ : (k : ℚ) ≤ n := by exact_mod_cast hkn
  have hprod : ((g : ℚ)-2)*((g : ℚ)-3) ≤ ((k : ℚ)-1)*((k : ℚ)-2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < ((g : ℚ)-2)*((g : ℚ)-3) :=
    mul_pos (by linarith) (by linarith)
  have hent : 1 - 1 / (g : ℚ) < 1 :=
    sub_lt_self _ (by positivity)
  have hw : matroidCircuitInsertionCharge g < ((k : ℚ)-1)*((k : ℚ)-2)/6 := by
    rw [matroidCircuitInsertionCharge_factor g hg]
    apply div_lt_div_of_pos_right _ (by norm_num)
    calc
      _ = (1 - 1 / (g : ℚ)) * (((g : ℚ)-2)*((g : ℚ)-3)) := by ring
      _ < 1 * (((g : ℚ)-2)*((g : ℚ)-3)) := mul_lt_mul_of_pos_right hent hpos
      _ ≤ _ := by rwa [one_mul]
  have hstrict := mul_lt_mul_of_pos_left hw (show 0 < (k : ℚ) by linarith)
  have hcharge : 0 ≤ matroidCircuitInsertionCharge g := by
    unfold matroidCircuitInsertionCharge
    positivity
  have hcomp := mul_nonneg hcharge (sub_nonneg.mpr hknQ)
  rw [matroidGirthLayerWeight, choose_three_cast k]
  nlinarith only [hstrict, hcomp, show (0 : ℚ) ≤ ((k-1).choose 3 : ℚ) by positivity]

/-- Exact layer comparison, with the remaining correction recording the
excess charge of each circuit over the girth rate. -/
theorem matroidSphereCount_eq_girthWeightedLayers {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (g : ℕ) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) =
      (∑ k ∈ Finset.range (M.E.toFinset.card + 1),
        (matroidIndependentLayerCount M k : ℚ) * matroidGirthLayerWeight M.E.toFinset.card g k) +
      ∑ C ∈ matroidCircuitFinsets M,
        (matroidCircuitInsertionCharge C.card - matroidCircuitInsertionCharge g) *
          ((C.card : ℚ) * matroidCircuitContractionCount M C) := by
  have hcount := congrArg (fun k : ℕ => (k : ℚ))
    (matroidInGroundIllegalPairs_card_eq_circuit_sum M)
  push_cast at hcount
  let w := fun k : ℕ => (k.choose 3 : ℚ) + ((k-1).choose 3 : ℚ)
  have hweighted :
      (∑ I ∈ (matroidIndependenceFamily M).toFinset,
        matroidGirthLayerWeight M.E.toFinset.card g I.card) =
        (∑ I ∈ (matroidIndependenceFamily M).toFinset, w I.card) +
          matroidCircuitInsertionCharge g * (matroidInGroundIllegalPairs M).card := by
    simp only [matroidGirthLayerWeight, w, Finset.sum_add_distrib, Finset.mul_sum,
      matroidInGroundIllegalPairs_card_eq_sum]
  have hcorr :
      (∑ C ∈ matroidCircuitFinsets M, ((C.card-1).choose 3 : ℚ) * matroidCircuitContractionCount M C) =
        ∑ C ∈ matroidCircuitFinsets M, matroidCircuitInsertionCharge C.card *
          ((C.card : ℚ) * matroidCircuitContractionCount M C) := by
    apply Finset.sum_congr rfl
    intro C hC
    have hne : (C.card : ℚ) ≠ 0 := by
      have hc := ((mem_matroidCircuitFinsets M C).mp hC).nonempty
      exact_mod_cast (Finset.card_ne_zero.mpr (by simpa using hc))
    conv_rhs => rw [← mul_assoc, matroidCircuitInsertionCharge, div_mul_cancel₀ _ hne]
  rw [matroidExplicitGlobalSphereCount_circuitFormula, ← sum_independent_layers, hweighted, hcount]
  simp only [faceSizeSphereCount, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, w, hcorr,
    sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A set smaller than every circuit is independent if it lies in the ground. -/
theorem matroidIndep_of_card_lt_circuits {α : Type*} [Fintype α]
    (M : Matroid α) {g : ℕ}
    (hG : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card)
    (I : Finset α) (hI : I ⊆ M.E.toFinset) (hk : I.card < g) : M.Indep (I : Set α) := by
  have he : (I : Set α) ⊆ M.E := by simpa using hI
  by_contra hi
  obtain ⟨C, hCI, hC⟩ := ((Matroid.not_indep_iff he).mp hi).exists_isCircuit_subset
  have hc := hG C.toFinset ((mem_matroidCircuitFinsets M _).mpr (by simpa using hC))
  have hle : C.toFinset.card ≤ I.card := Finset.card_le_card (by simpa using hCI)
  omega

theorem matroidIndependentLayerCount_of_lt_circuits {α : Type*} [Fintype α]
    (M : Matroid α) {g k : ℕ}
    (hG : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card) (hk : k < g) :
    matroidIndependentLayerCount M k = M.E.toFinset.card.choose k := by
  have he : matroidIndependentLayerFinsets M k = M.E.toFinset.powersetCard k := by
    ext I
    rw [mem_matroidIndependentLayerFinsets, Finset.mem_powersetCard]
    constructor
    · exact fun ⟨hI, hc⟩ => ⟨by simpa using hI.subset_ground, hc⟩
    · exact fun ⟨hI, hc⟩ => ⟨matroidIndep_of_card_lt_circuits M hG I hI (by rwa [hc]), hc⟩
  simp [matroidIndependentLayerCount, he]

theorem matroidCircuitInsertionCharge_eq_zero {g : ℕ} (hg : g ≤ 3) :
    matroidCircuitInsertionCharge g = 0 := by
  rw [matroidCircuitInsertionCharge, Nat.choose_eq_zero_of_lt (by omega : g-1 < 3)]
  simp

theorem matroidCircuitInsertionCharge_monotone : Monotone matroidCircuitInsertionCharge := by
  intro g s hs
  by_cases hg : 4 ≤ g
  · exact matroidCircuitInsertionCharge_le hg hs
  · rw [matroidCircuitInsertionCharge_eq_zero (by omega)]
    unfold matroidCircuitInsertionCharge
    positivity

private theorem matroidGirthLayerWeight_nonneg {n g k : ℕ}
    (hk : g-1 ≤ k) (hkn : k ≤ n) : 0 ≤ matroidGirthLayerWeight n g k := by
  by_cases hg : 4 ≤ g
  · exact (matroidGirthLayerWeight_pos hg hk hkn).le
  · rw [matroidGirthLayerWeight, matroidCircuitInsertionCharge_eq_zero (by omega), zero_mul, add_zero]
    positivity

private theorem matroidGirthLayerWeight_pos_of_three_le {n g k : ℕ}
    (hk : g-1 ≤ k) (hk3 : 3 ≤ k) (hkn : k ≤ n) : 0 < matroidGirthLayerWeight n g k := by
  by_cases hg : 4 ≤ g
  · exact matroidGirthLayerWeight_pos hg hk hkn
  · rw [matroidGirthLayerWeight, matroidCircuitInsertionCharge_eq_zero (by omega), zero_mul, add_zero]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast Nat.choose_pos hk3) (by positivity)

/-- Charging all dependent extensions at the girth rate gives a lower bound. -/
theorem matroidSphereCount_girthWeightedLayers_le {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) {g : ℕ}
    (hG : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card) :
    (∑ k ∈ Finset.range (M.E.toFinset.card + 1),
      (matroidIndependentLayerCount M k : ℚ) * matroidGirthLayerWeight M.E.toFinset.card g k) ≤
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) := by
  let D := matroidIndependenceFamily M
  have hcharge : matroidCircuitInsertionCharge g * (matroidInGroundIllegalPairs M).card ≤
      (illegalInsertionWeightedCount D : ℚ) := by
    rw [matroidIllegalWeighted_eq_circuitInsertionCharges,
      mul_comm (matroidCircuitInsertionCharge g), ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hc := (mem_matroidMarkedCircuitPairs M _ _).mp (matroidCircuitTag_mem M p hp)
    exact matroidCircuitInsertionCharge_monotone (hG _ ((mem_matroidCircuitFinsets M _).mpr hc.1))
  rw [← sum_independent_layers, explicitGlobalSphereCount_eq_faceSize_add_illegal
    (matroidIndependenceFamily_downClosed M)]
  simp only [matroidGirthLayerWeight, faceSizeSphereCount, Nat.cast_add, Nat.cast_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← matroidInGroundIllegalPairs_card_eq_sum]
  linarith

/-- A layerwise minimizer whose circuits all have the girth size minimizes
the sphere count. Equality also forces equality of the layers of sizes at least three. -/
theorem matroidSphereCount_le_of_independentLayerCounts_of_girth {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (M : Matroid α) (N : Matroid β) {g : ℕ}
    (hn : N.E.toFinset.card = M.E.toFinset.card)
    (hM : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card)
    (hN : ∀ C ∈ matroidCircuitFinsets N, C.card = g)
    (hI : ∀ k, matroidIndependentLayerCount N k ≤ matroidIndependentLayerCount M k) :
    (explicitGlobalSphereCount (matroidIndependenceFamily N) : ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily N) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) →
      ∀ k ≤ M.E.toFinset.card, 3 ≤ k →
        matroidIndependentLayerCount N k = matroidIndependentLayerCount M k) := by
  let n := M.E.toFinset.card
  let L := matroidGirthLayerWeight n g
  let wtM := fun k => (matroidIndependentLayerCount M k : ℚ) * L k
  let wtN := fun k => (matroidIndependentLayerCount N k : ℚ) * L k
  have hs : ∀ k < g-1, matroidIndependentLayerCount N k = matroidIndependentLayerCount M k := by
    intro k hk
    have hk' : k < g := by omega
    rw [matroidIndependentLayerCount_of_lt_circuits N (fun C hC => (hN C hC).ge) hk',
      matroidIndependentLayerCount_of_lt_circuits M hM hk', hn]
  have hw (k : ℕ) (hk : k ∈ Finset.range (n+1)) : wtN k ≤ wtM k := by
    by_cases h : k < g-1
    · simp only [wtN, wtM, hs k h, le_refl]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI k)
        (matroidGirthLayerWeight_nonneg (by omega) (by simpa using Finset.mem_range.mp hk))
  have hm : (∑ k ∈ Finset.range (n+1), wtM k) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) :=
    matroidSphereCount_girthWeightedLayers_le M hM
  have he : (explicitGlobalSphereCount (matroidIndependenceFamily N) : ℚ) =
      ∑ k ∈ Finset.range (n+1), wtN k := by
    rw [matroidSphereCount_eq_girthWeightedLayers N g, hn]
    have hz : (∑ C ∈ matroidCircuitFinsets N,
        (matroidCircuitInsertionCharge C.card - matroidCircuitInsertionCharge g) *
          ((C.card : ℚ) * matroidCircuitContractionCount N C)) = 0 := by
      apply Finset.sum_eq_zero
      intro C hC
      rw [hN C hC, sub_self, zero_mul]
    rw [hz, add_zero]
  constructor
  · rw [he]
    exact (Finset.sum_le_sum hw).trans hm
  · intro heq k hk hk3
    apply le_antisymm (hI k)
    by_contra! hlt
    have hkg : g-1 ≤ k := by
      by_contra! hh
      exact hlt.ne (hs k hh)
    have hlt' : wtN k < wtM k :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (matroidGirthLayerWeight_pos_of_three_le hkg hk3 hk)
    have ht := Finset.sum_lt_sum hw ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hlt'⟩
    rw [← he] at ht
    exact (ht.trans_le hm).ne heq

/-- For girth at least four, equality also recovers the layers of sizes below three. -/
theorem matroidSphereCount_le_of_independentLayerCounts {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (M : Matroid α) (N : Matroid β) {g : ℕ} (hg : 4 ≤ g)
    (hn : N.E.toFinset.card = M.E.toFinset.card)
    (hM : ∀ C ∈ matroidCircuitFinsets M, g ≤ C.card)
    (hN : ∀ C ∈ matroidCircuitFinsets N, C.card = g)
    (hI : ∀ k, matroidIndependentLayerCount N k ≤ matroidIndependentLayerCount M k) :
    (explicitGlobalSphereCount (matroidIndependenceFamily N) : ℚ) ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) ∧
    ((explicitGlobalSphereCount (matroidIndependenceFamily N) : ℚ) =
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) →
      ∀ k ≤ M.E.toFinset.card, matroidIndependentLayerCount N k = matroidIndependentLayerCount M k) := by
  obtain ⟨hmin, heq⟩ := matroidSphereCount_le_of_independentLayerCounts_of_girth M N hn hM hN hI
  refine ⟨hmin, fun h k hk => ?_⟩
  by_cases hk3 : 3 ≤ k
  · exact heq h k hk hk3
  · have hkg : k < g := by omega
    rw [matroidIndependentLayerCount_of_lt_circuits N (fun C hC => (hN C hC).ge) hkg,
      matroidIndependentLayerCount_of_lt_circuits M hM hkg, hn]

end

end DaisyRips
