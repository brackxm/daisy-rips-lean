/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.MarkedDownsetLanguages
import DaisyRips.Topology.CountedFiltration
import Mathlib.Data.Nat.Choose.Cast

open Finset Polynomial
open scoped Classical

namespace DaisyRips

private def pairSupportEquiv (n : ℕ) :
    Finset (Fin n) × Finset (Fin n) ≃ (Fin n → Bool × Bool) where
  toFun p i := (supportWordBit p.1 i, supportWordBit p.2 i)
  invFun f := (bitsSupport (fun i => (f i).1), bitsSupport (fun i => (f i).2))
  left_inv p := by simp
  right_inv f := by
    funext i
    exact Prod.ext (congrFun (supportWordBit_bitsSupport _) i)
      (congrFun (supportWordBit_bitsSupport _) i)

private def swapSupportEquiv (n k : ℕ) :
    Finset (Fin n) × Finset (Fin n) × (Fin k → Finset (Fin n)) ≃
      (Fin n → Bool × Bool × (Fin k → Bool)) where
  toFun p i := (supportWordBit p.1 i, supportWordBit p.2.1 i,
    fun j => supportWordBit (p.2.2 j) i)
  invFun f := (bitsSupport (fun i => (f i).1), bitsSupport (fun i => (f i).2.1),
    fun j => bitsSupport (fun i => (f i).2.2 j))
  left_inv p := by
    apply Prod.ext (bitsSupport_supportWordBit _)
    apply Prod.ext (bitsSupport_supportWordBit _)
    funext j
    exact bitsSupport_supportWordBit _
  right_inv f := by
    funext i
    apply Prod.ext (congrFun (supportWordBit_bitsSupport _) i)
    apply Prod.ext (congrFun (supportWordBit_bitsSupport _) i)
    funext j
    exact congrFun (supportWordBit_bitsSupport _) i

private theorem languageLengthCount_eq_card {α : Type*} [Fintype α] (L : Language α) (n : ℕ) :
    languageLengthCount L n = Fintype.card {f : Fin n → α // List.ofFn f ∈ L} :=
  (Fintype.card_subtype _).symm

private abbrev FaceMarks (L : Language Bool) (n : ℕ) :=
  Σ S : (regularDownsetSlice L n).toFinset, ↑(S.val.powersetCard 3)

private noncomputable def faceMarksEquiv (L : Language Bool) (n : ℕ) :
    FaceMarks L n ≃ {w : Fin n → Bool × Bool // List.ofFn w ∈ tripleMarkedLanguage L} := by
  let e := pairSupportEquiv n
  let pack (p : FaceMarks L n) :
      {w : Fin n → Bool × Bool // List.ofFn w ∈ tripleMarkedLanguage L} :=
    ⟨e (p.1.val, p.2.val), (tripleMarkedLanguage_iff L _ _).mpr
      ⟨Set.mem_toFinset.mp p.1.prop, p.2.prop⟩⟩
  apply Equiv.ofBijective pack
  constructor
  · rintro ⟨S, T⟩ ⟨S', T'⟩ he
    have hpair := Prod.mk.inj (e.injective (congrArg Subtype.val he))
    have hS : S = S' := Subtype.ext hpair.1
    subst S'
    have hT : T = T' := Subtype.ext hpair.2
    subst T'
    rfl
  · intro w
    obtain ⟨⟨S, T⟩, h⟩ := e.surjective w.val
    have hm : List.ofFn (e (S, T)) ∈ tripleMarkedLanguage L := h ▸ w.prop
    obtain ⟨hS, hT⟩ := (tripleMarkedLanguage_iff L S T).mp hm
    exact ⟨⟨⟨S, Set.mem_toFinset.mpr hS⟩, ⟨T, hT⟩⟩, Subtype.ext h⟩

theorem tripleMarkedLanguage_lengthCount (L : Language Bool) (n : ℕ) :
    languageLengthCount (tripleMarkedLanguage L) n =
      ∑ S ∈ (regularDownsetSlice L n).toFinset, S.card.choose 3 := by
  rw [languageLengthCount_eq_card, ← Fintype.card_congr (faceMarksEquiv L n)]
  rw [Fintype.card_sigma]
  change (∑ S : (regularDownsetSlice L n).toFinset,
    Fintype.card ↑(S.val.powersetCard 3)) = _
  simp only [Fintype.card_coe, Finset.card_powersetCard]
  exact Finset.sum_coe_sort (regularDownsetSlice L n).toFinset
    (fun S : Finset (Fin n) => S.card.choose 3)

private noncomputable abbrev Eligible (L : Language Bool) {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :=
  ↑(eligibleSwapIndices (regularDownsetSlice L n) S j)

private abbrev SwapMarks (L : Language Bool) (n k : ℕ) :=
  Σ S : (regularDownsetSlice L n).toFinset,
    Σ j : (Finset.univ \ S.val : Finset (Fin n)), Fin k → Eligible L S.val j.val

private noncomputable def swapMarksEquiv (L : Language Bool) (n k : ℕ) :
    SwapMarks L n k ≃
      {w : Fin n → Bool × Bool × (Fin k → Bool) // List.ofFn w ∈ swapMarkedLanguage L k} := by
  let e := swapSupportEquiv n k
  let pack (p : SwapMarks L n k) :
      {w : Fin n → Bool × Bool × (Fin k → Bool) // List.ofFn w ∈ swapMarkedLanguage L k} :=
    ⟨e (p.1.val, {p.2.1.val}, fun a => {(p.2.2 a).val}), (swapMarkedLanguage_iff L _ _ _).mpr
      ⟨Set.mem_toFinset.mp p.1.prop, p.2.1.val, rfl, (Finset.mem_sdiff.mp p.2.1.prop).2,
        fun a => ⟨(p.2.2 a).val, rfl, (p.2.2 a).prop⟩⟩⟩
  apply Equiv.ofBijective pack
  constructor
  · rintro ⟨S, j, I⟩ ⟨S', j', I'⟩ he
    have hp := Prod.mk.inj (e.injective (congrArg Subtype.val he))
    have hS : S = S' := Subtype.ext hp.1
    subst S'
    obtain ⟨hjj, hII⟩ := Prod.mk.inj hp.2
    have hj : j = j' := Subtype.ext (Finset.singleton_injective hjj)
    subst j'
    have hI : I = I' := by
      funext a
      exact Subtype.ext (Finset.singleton_injective (congrFun hII a))
    subst I'
    rfl
  · intro w
    obtain ⟨⟨S, J, T⟩, h⟩ := e.surjective w.val
    have hm : List.ofFn (e (S, J, T)) ∈ swapMarkedLanguage L k := h ▸ w.prop
    obtain ⟨hS, j, rfl, hj, hT⟩ := (swapMarkedLanguage_iff L S J T).mp hm
    let I (a : Fin k) : Eligible L S j := ⟨(hT a).choose, (hT a).choose_spec.2⟩
    have hI : (fun a => {(I a).val}) = T := by
      funext a
      exact (hT a).choose_spec.1.symm
    refine ⟨⟨⟨S, Set.mem_toFinset.mpr hS⟩, ⟨j, by simp [hj]⟩, I⟩, Subtype.ext ?_⟩
    change e (S, {j}, fun a => {(I a).val}) = w.val
    rw [hI, h]

/-- Independently marked repairs give powers of the eligible-swap count. -/
theorem swapMarkedLanguage_lengthCount (L : Language Bool) (n k : ℕ) :
    languageLengthCount (swapMarkedLanguage L k) n =
      ∑ S ∈ (regularDownsetSlice L n).toFinset, ∑ j ∈ (Finset.univ \ S),
        eligibleSwapCount (regularDownsetSlice L n) S j ^ k := by
  rw [languageLengthCount_eq_card, ← Fintype.card_congr (swapMarksEquiv L n k)]
  simp only [SwapMarks, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  change (∑ S : (regularDownsetSlice L n).toFinset,
    ∑ j : (Finset.univ \ S.val : Finset (Fin n)),
      Fintype.card ↑(eligibleSwapIndices (regularDownsetSlice L n) S.val j.val) ^ k) = _
  simp only [Fintype.card_coe, eligibleSwapCount]
  let D := (regularDownsetSlice L n).toFinset
  let e (S : Finset (Fin n)) (j : Fin n) :=
    (eligibleSwapIndices (regularDownsetSlice L n) S j).card ^ k
  change (∑ S : D, ∑ j : (Finset.univ \ S.val : Finset (Fin n)), e S.val j.val) =
    ∑ S ∈ D, ∑ j ∈ Finset.univ \ S, e S j
  calc
    _ = ∑ S : D, ∑ j ∈ Finset.univ \ S.val, e S.val j := by
      exact Finset.sum_congr rfl fun S _ => Finset.sum_coe_sort _ _
    _ = _ := Finset.sum_coe_sort D (fun S => ∑ j ∈ Finset.univ \ S, e S j)

private theorem map_mem_ofFn_iff {α β : Type*} (f : α → β) (L : Language α)
    {n : ℕ} (w : Fin n → β) :
    List.ofFn w ∈ Language.map f L ↔
      ∃ v : Fin n → α, List.ofFn v ∈ L ∧ f ∘ v = w := by
  change (∃ v ∈ L, List.map f v = List.ofFn w) ↔ _
  constructor
  · rintro ⟨v, hv, he⟩
    have hlen : v.length = n := by simpa using congrArg List.length he
    let u (i : Fin n) := v.get (Fin.cast hlen.symm i)
    have hu : List.ofFn u = v := by
      rw [← List.ofFn_get v]
      exact (List.ofFn_congr hlen v.get).symm
    rw [← hu, List.map_ofFn, List.ofFn_inj] at he
    exact ⟨u, hu ▸ hv, he⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨List.ofFn v, hv, List.map_ofFn⟩

theorem repairExistsLanguage_iff (L : Language Bool) {n : ℕ} (S J : Finset (Fin n)) :
    List.ofFn (fun i => (supportWordBit S i, supportWordBit J i)) ∈ repairExistsLanguage L ↔
      S ∈ regularDownsetSlice L n ∧
        ∃ j, J = {j} ∧ j ∉ S ∧ (eligibleSwapIndices (regularDownsetSlice L n) S j).Nonempty := by
  let f : Bool × Bool × (Fin 1 → Bool) → Bool × Bool := fun a => (a.1, a.2.1)
  change List.ofFn (pairSupportEquiv n (S, J)) ∈ Language.map f (swapMarkedLanguage L 1) ↔ _
  rw [map_mem_ofFn_iff]
  let e := swapSupportEquiv n 1
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨⟨S', J', T⟩, rfl⟩ := e.surjective w
    change pairSupportEquiv n (S', J') = pairSupportEquiv n (S, J) at he
    obtain ⟨hS', hJ'⟩ := Prod.mk.inj ((pairSupportEquiv n).injective he)
    subst S'
    subst J'
    obtain ⟨hS, j, hJ, hj, hT⟩ := (swapMarkedLanguage_iff L S J T).mp hw
    obtain ⟨i, _, hi⟩ := hT 0
    exact ⟨hS, j, hJ, hj, i, hi⟩
  · rintro ⟨hS, j, rfl, hj, i, hi⟩
    exact ⟨e (S, {j}, fun _ => {i}), (swapMarkedLanguage_iff L S {j} _).mpr
      ⟨hS, j, rfl, hj, fun _ => ⟨i, rfl, hi⟩⟩, rfl⟩

private abbrev RepairExistsMarks (L : Language Bool) (n : ℕ) :=
  Σ S : (regularDownsetSlice L n).toFinset,
    {j : (Finset.univ \ S.val : Finset (Fin n)) //
      (eligibleSwapIndices (regularDownsetSlice L n) S.val j.val).Nonempty}

private noncomputable def repairExistsMarksEquiv (L : Language Bool) (n : ℕ) :
    RepairExistsMarks L n ≃
      {w : Fin n → Bool × Bool // List.ofFn w ∈ repairExistsLanguage L} := by
  let e := pairSupportEquiv n
  let pack (p : RepairExistsMarks L n) :
      {w : Fin n → Bool × Bool // List.ofFn w ∈ repairExistsLanguage L} :=
    ⟨e (p.1.val, {p.2.val.val}), (repairExistsLanguage_iff L _ _).mpr
      ⟨Set.mem_toFinset.mp p.1.prop, p.2.val.val, rfl, (Finset.mem_sdiff.mp p.2.val.prop).2,
        p.2.prop⟩⟩
  apply Equiv.ofBijective pack
  constructor
  · rintro ⟨S, j⟩ ⟨S', j'⟩ he
    have hp := Prod.mk.inj (e.injective (congrArg Subtype.val he))
    have hS : S = S' := Subtype.ext hp.1
    subst S'
    have hj : j = j' := Subtype.ext (Subtype.ext (Finset.singleton_injective hp.2))
    subst j'
    rfl
  · intro w
    obtain ⟨⟨S, J⟩, h⟩ := e.surjective w.val
    have hm : List.ofFn (e (S, J)) ∈ repairExistsLanguage L := h ▸ w.prop
    obtain ⟨hS, j, rfl, hj, hi⟩ := (repairExistsLanguage_iff L S J).mp hm
    exact ⟨⟨⟨S, Set.mem_toFinset.mpr hS⟩, ⟨⟨j, by simp [hj]⟩, hi⟩⟩, Subtype.ext h⟩

theorem repairExistsLanguage_lengthCount (L : Language Bool) (n : ℕ) :
    languageLengthCount (repairExistsLanguage L) n =
      ∑ S ∈ (regularDownsetSlice L n).toFinset, ∑ j ∈ (Finset.univ \ S),
        if eligibleSwapCount (regularDownsetSlice L n) S j ≠ 0 then 1 else 0 := by
  rw [languageLengthCount_eq_card, ← Fintype.card_congr (repairExistsMarksEquiv L n)]
  simp only [RepairExistsMarks, Fintype.card_sigma]
  let D := (regularDownsetSlice L n).toFinset
  let count (S : Finset (Fin n)) := Fintype.card
    {j : (Finset.univ \ S : Finset (Fin n)) //
      (eligibleSwapIndices (regularDownsetSlice L n) S j.val).Nonempty}
  change (∑ S : D, count S.val) = _
  rw [Finset.sum_coe_sort D count]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only [count]
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [eligibleSwapCount, Finset.card_ne_zero]
  exact Finset.sum_coe_sort (Finset.univ \ S)
    (fun j => if (eligibleSwapIndices (regularDownsetSlice L n) S j).Nonempty then (1 : ℕ) else 0)

private theorem repairCount_eq_marked (e : ℕ) :
    (((e - 1).choose 2 : ℕ) : ℚ) = (e : ℚ) ^ 2 / 2 - 3 * (e : ℚ) / 2 +
      (if e ≠ 0 then 1 else 0) := by
  cases e with
  | zero => norm_num
  | succ e =>
    simp [Nat.cast_choose_two]
    ring

/-- The signed expression counts the local repair pairs using the first two
moments of the eligible-repair count and the indicator of a nonempty repair set. -/
theorem regularDownsetSphereCount_eq_marked (L : Language Bool) (n : ℕ) :
    (explicitGlobalSphereCount (regularDownsetSlice L n) : ℚ) =
      (languageLengthCount (tripleMarkedLanguage L) n : ℚ) +
      (languageLengthCount (swapMarkedLanguage L 2) n : ℚ) / 2 -
      3 * (languageLengthCount (swapMarkedLanguage L 1) n : ℚ) / 2 +
      (languageLengthCount (repairExistsLanguage L) n : ℚ) := by
  rw [tripleMarkedLanguage_lengthCount, swapMarkedLanguage_lengthCount,
    swapMarkedLanguage_lengthCount, repairExistsLanguage_lengthCount]
  simp only [explicitGlobalSphereCount, explicitLocalSphereCount, Nat.cast_sum, Nat.cast_add,
    Nat.cast_pow, pow_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib]
  simp_rw [repairCount_eq_marked, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  ring

private def HasUnitDenominator (F : PowerSeries ℚ) : Prop :=
  ∃ D P : Polynomial ℚ, D.eval 0 = 1 ∧ (D : PowerSeries ℚ) * F = P

private theorem hasUnitDenominator_add_scaled {F G : PowerSeries ℚ}
    (hF : HasUnitDenominator F) (hG : HasUnitDenominator G) (a : ℚ) :
    HasUnitDenominator (F + PowerSeries.C a * G) := by
  obtain ⟨D, P, hD, hP⟩ := hF
  obtain ⟨E, Q, hE, hQ⟩ := hG
  refine ⟨D * E, E * P + C a * D * Q, by simp [hD, hE], ?_⟩
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_C]
  calc
    _ = (E : PowerSeries ℚ) * ((D : PowerSeries ℚ) * F) +
        PowerSeries.C a * (D : PowerSeries ℚ) * ((E : PowerSeries ℚ) * G) := by ring
    _ = _ := by rw [hP, hQ]

/-- The actual sphere-count series of a regular binary downset language has
a polynomial denominator with constant coefficient one. -/
theorem regularDownsetSphereSeries_mul_polynomial {L : Language Bool} (hL : L.IsRegular) :
    ∃ D P : Polynomial ℚ, D.eval 0 = 1 ∧
      (D : PowerSeries ℚ) * PowerSeries.mk (fun n =>
        (explicitGlobalSphereCount (regularDownsetSlice L n) : ℚ)) = P := by
  let T := PowerSeries.mk (fun n => (languageLengthCount (tripleMarkedLanguage L) n : ℚ))
  let R (k : ℕ) := PowerSeries.mk (fun n => (languageLengthCount (swapMarkedLanguage L k) n : ℚ))
  let E := PowerSeries.mk (fun n => (languageLengthCount (repairExistsLanguage L) n : ℚ))
  have hT : HasUnitDenominator T :=
    regularLanguage_lengthSeries_mul_polynomial (tripleMarkedLanguage_isRegular hL)
  have hR (k : ℕ) : HasUnitDenominator (R k) :=
    regularLanguage_lengthSeries_mul_polynomial (swapMarkedLanguage_isRegular hL k)
  have hE : HasUnitDenominator E :=
    regularLanguage_lengthSeries_mul_polynomial (repairExistsLanguage_isRegular hL)
  have he : PowerSeries.mk (fun n => (explicitGlobalSphereCount (regularDownsetSlice L n) : ℚ)) =
      T + PowerSeries.C (1 / 2) * R 2 + PowerSeries.C (-(3 / 2)) * R 1 + PowerSeries.C 1 * E := by
    apply PowerSeries.ext
    intro n
    simp only [T, R, E, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      regularDownsetSphereCount_eq_marked]
    ring
  rw [he]
  exact hasUnitDenominator_add_scaled
    (hasUnitDenominator_add_scaled (hasUnitDenominator_add_scaled hT (hR 2) _) (hR 1) _) hE _

theorem regularDownsetSphereCount_isSolution {L : Language Bool} (hL : L.IsRegular) :
    ∃ E : LinearRecurrence ℚ,
      E.IsSolution (fun n => (explicitGlobalSphereCount (regularDownsetSlice L n) : ℚ)) := by
  obtain ⟨D, P, hD, hP⟩ := regularDownsetSphereSeries_mul_polynomial hL
  exact isSolution_of_generatingSeries_mul_polynomial hD hP

open _root_.ContinuousMap in
/-- For nonempty downclosed slices the recurrence counts exactly the spheres
in the scale-two Rips realizations. -/
theorem regularDownsetSphereModel_isSolution {L : Language Bool} (hL : L.IsRegular)
    (hD : ∀ n, DownClosed (regularDownsetSlice L n))
    (hne : ∀ n, (regularDownsetSlice L n).Nonempty) :
    ∃ E : LinearRecurrence ℚ,
      E.IsSolution (fun n => (explicitGlobalSphereCount (regularDownsetSlice L n) : ℚ)) ∧
        ∀ n, Nonempty
          (geometricRealization (scaleTwoRipsComplex (regularDownsetSlice L n)) ≃ₕ
            SphereBouquetThree (explicitGlobalSphereCount (regularDownsetSlice L n))) := by
  obtain ⟨E, hE⟩ := regularDownsetSphereCount_isSolution hL
  exact ⟨E, hE, fun n => scaleTwoRips_countedSphereModel (hD n) (hne n)⟩

end DaisyRips
