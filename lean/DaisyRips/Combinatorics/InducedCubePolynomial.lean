/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.CubePolynomial
import DaisyRips.Combinatorics.DaisyCubeMetric

open Finset SimpleGraph
open scoped Classical symmDiff

namespace DaisyRips

private theorem hypercubeGraph_adj_toggle {α : Type*} [DecidableEq α] (S : Finset α) (i : α) :
    (hypercubeGraph α).Adj S (S ∆ {i}) := by
  change (S ∆ (S ∆ {i})).card = 1
  rw [symmDiff_symmDiff_cancel_left, Finset.card_singleton]

private theorem parallel_edge_symmDiff {α : Type*} [DecidableEq α]
    {A B C D : Finset α} (hac : A ≠ C) (hbd : B ≠ D)
    (hab : (hypercubeGraph α).Adj A B) (hbc : (hypercubeGraph α).Adj B C)
    (hcd : (hypercubeGraph α).Adj C D) (had : (hypercubeGraph α).Adj A D) :
    A ∆ B = C ∆ D := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hab
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hbc
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcd
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp had
  have he : ({a} : Finset α) ∆ {b} = {d} ∆ {c} := by
    rw [← ha, ← hb, ← hc, ← hd, symmDiff_comm C D, symmDiff_assoc,
      symmDiff_symmDiff_cancel_left, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  have hne : a ≠ b := by
    intro h
    apply hac
    apply Finset.symmDiff_eq_empty.mp
    calc
      A ∆ C = (A ∆ B) ∆ (B ∆ C) := by
        rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
      _ = ∅ := by rw [ha,hb,h]; simp
  have hne' : a ≠ d := by
    intro h
    apply hbd
    exact symmDiff_right_injective A (ha.trans (h ▸ hd.symm))
  have hm : a ∈ ({d} : Finset α) ∆ {c} := by
    rw [← he]
    simp [Finset.mem_symmDiff, hne]
  have heq : a = c := by
    by_contra hn
    simp [Finset.mem_symmDiff, hne', hn] at hm
  rw [ha, hc, heq]

private theorem edge_label_fixed {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (f : Finset ι ↪ Finset α)
    (hf : ∀ ⦃U V⦄, (hypercubeGraph ι).Adj U V → (hypercubeGraph α).Adj (f U) (f V))
    (i : ι) (S : Finset ι) :
    f S ∆ f (S ∆ {i}) = f ∅ ∆ f {i} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hJ : S ∆ {j} = insert j S := by
      ext x
      by_cases hx : x = j
      · subst x
        simp [Finset.mem_symmDiff, hj]
      · simp [Finset.mem_symmDiff, hx]
    rw [← hJ]
    by_cases h : j = i
    · subst j
      rw [symmDiff_symmDiff_cancel_right, symmDiff_comm, ih]
    · have hT : S ∆ {j} ∆ {i} = S ∆ {i} ∆ {j} := symmDiff_right_comm _ _ _
      calc
        f (S ∆ {j}) ∆ f (S ∆ {j} ∆ {i}) =
            f (S ∆ {i}) ∆ f S :=
          parallel_edge_symmDiff
            (fun he => h (Finset.singleton_inj.mp ((symmDiff_right_injective S) (f.injective he))))
            (fun he => h (Finset.singleton_inj.mp (by
              have hh := f.injective he
              have hs : ({j} : Finset ι) ∆ {i} = ⊥ := by
                apply symmDiff_right_injective S
                simpa only [symmDiff_assoc, symmDiff_bot] using hh
              exact symmDiff_eq_bot.mp hs)))
            (hf (hypercubeGraph_adj_toggle (S ∆ {j}) i))
            (hf (hT ▸ ((hypercubeGraph_adj_toggle (S ∆ {i}) j).symm)))
            (hf ((hypercubeGraph_adj_toggle S i).symm))
            (hf ((hypercubeGraph_adj_toggle S j).symm))
        _ = f ∅ ∆ f {i} := (symmDiff_comm _ _).trans ih

/-- An injective map of hypercube edges sends each source coordinate to
a fixed, distinct target coordinate. -/
theorem hypercube_edgeEmbedding_eq_translate {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (f : Finset ι ↪ Finset α)
    (hf : ∀ ⦃U V⦄, (hypercubeGraph ι).Adj U V → (hypercubeGraph α).Adj (f U) (f V)) :
    ∃ e : ι ↪ α, ∀ S, f S = f ∅ ∆ S.map e := by
  have he (i : ι) : ∃ a, f ∅ ∆ f {i} = {a} := by
    have ha := hypercubeGraph_adj_toggle (∅ : Finset ι) i
    change (hypercubeGraph ι).Adj ∅ ((⊥ : Finset ι) ∆ {i}) at ha
    rw [bot_symmDiff] at ha
    exact Finset.card_eq_one.mp (hf ha)
  let e : ι ↪ α :=
    ⟨fun i => (he i).choose, fun i j h => by
      change (he i).choose = (he j).choose at h
      apply Finset.singleton_inj.mp
      apply f.injective
      apply symmDiff_right_injective (f ∅)
      exact (he i).choose_spec.trans
        ((congrArg (fun a : α => ({a} : Finset α)) h).trans (he j).choose_spec.symm)⟩
  refine ⟨e, fun S => ?_⟩
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.map_empty]
    exact (symmDiff_bot _).symm
  | @insert i S hi ih =>
    have hI : S ∆ {i} = insert i S := by
      ext x
      by_cases hx : x = i
      · subst x
        simp [Finset.mem_symmDiff, hi]
      · simp [Finset.mem_symmDiff, hx]
    have hlabel := edge_label_fixed f hf i S
    rw [hI, (he i).choose_spec] at hlabel
    have hmap : S.map e ∆ {e i} = (insert i S).map e := by
      ext x
      by_cases hx : x = e i
      · subst x
        simp [Finset.mem_symmDiff, hi]
      · simp [Finset.mem_symmDiff, hx, Finset.map_insert]
    apply symmDiff_right_injective (f S)
    change f S ∆ f (insert i S) = f S ∆ (f ∅ ∆ (insert i S).map e)
    change f S ∆ f (insert i S) = {e i} at hlabel
    rw [hlabel, ih, ← hmap, symmDiff_symmDiff_symmDiff_comm,
      symmDiff_self, symmDiff_symmDiff_cancel_left, bot_symmDiff]
private theorem translate_range_eq_coordinateCubeVertices {ι α : Type*}
    [Fintype ι] [DecidableEq α] (B : Finset α) (e : ι ↪ α) :
    Set.range (fun S : Finset ι => B ∆ S.map e) =
      coordinateCubeVertices (B ∪ univ.map e) (univ.map e) := by
  let V := univ.map e
  have mapped (S : Finset ι) : S.map e ⊆ V := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have lower : (B ∪ V) \ V = B \ V := Finset.union_sdiff_right _ _
  ext A
  change (∃ S : Finset ι, B ∆ S.map e = A) ↔ (B ∪ V) \ V ⊆ A ∧ A ⊆ B ∪ V
  rw [lower]
  constructor
  · rintro ⟨S, rfl⟩
    constructor
    · intro a ha
      obtain ⟨hb, hv⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_symmDiff.mpr (Or.inl ⟨hb, fun hs => hv (mapped S hs)⟩)
    · intro a ha
      rcases Finset.mem_symmDiff.mp ha with h | h
      · exact Finset.mem_union.mpr (Or.inl h.1)
      · exact Finset.mem_union.mpr (Or.inr (mapped S h.1))
  · rintro ⟨hlo, hhi⟩
    have hrs : A ∆ B ⊆ V := by
      intro a ha
      rcases Finset.mem_symmDiff.mp ha with h | h
      · exact (Finset.mem_union.mp (hhi h.1)).resolve_left h.2
      · by_contra hv
        exact h.2 (hlo (Finset.mem_sdiff.mpr ⟨h.1, hv⟩))
    let S := (A ∆ B).preimage e e.injective.injOn
    have hmap : S.map e = A ∆ B := by
      ext a
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_preimage.mp hi
      · intro h
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hrs h)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr h, rfl⟩
    refine ⟨S, ?_⟩
    rw [hmap, symmDiff_comm A B, symmDiff_symmDiff_cancel_left]

private noncomputable def translateHypercubeIso {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (B : Finset α) (e : ι ↪ α) :
    hypercubeGraph ι ≃g booleanDownsetGraph (Set.range (fun S : Finset ι => B ∆ S.map e)) where
  toEquiv := Equiv.ofInjective _ (fun U V h => Finset.map_injective _ (symmDiff_right_injective B h))
  map_rel_iff' {U V} := by
    change ((B ∆ U.map e) ∆ (B ∆ V.map e)).card = 1 ↔ (U ∆ V).card = 1
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]
    have h : (U ∆ V).map e = U.map e ∆ V.map e := by
      simp only [Finset.symmDiff_def, Finset.map_union, Finset.map_sdiff]
    rw [← h, Finset.card_map]

/-- Vertex sets of induced copies of the cube in the daisy graph. -/
noncomputable def inducedHypercubes {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) (k : ℕ) : Finset (Set (Finset α)) :=
  univ.filter fun E => E ⊆ D ∧ Nonempty (hypercubeGraph (Fin k) ≃g booleanDownsetGraph E)

private theorem inducedHypercubes_eq_coordinateCubes_image
    {α : Type*} [DecidableEq α] [Fintype α] (D : Set (Finset α)) (k : ℕ) :
    inducedHypercubes D k = (coordinateCubes D k).image (fun p => coordinateCubeVertices p.1 p.2) := by
  ext E
  constructor
  · intro h
    obtain ⟨_, hED, ⟨iso⟩⟩ := Finset.mem_filter.mp h
    let f : Finset (Fin k) ↪ Finset α := iso.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hf : ∀ ⦃U V⦄, (hypercubeGraph (Fin k)).Adj U V → (hypercubeGraph α).Adj (f U) (f V) :=
      fun {_ _} h => iso.map_rel_iff.mpr h
    obtain ⟨e, he⟩ := hypercube_edgeEmbedding_eq_translate f hf
    let V := univ.map e
    let B := f ∅
    have hE : E = coordinateCubeVertices (B ∪ V) V := by
      have hR : Set.range f = E := by
        ext A
        exact ⟨fun ⟨x, hx⟩ => hx ▸ (iso x).prop, fun hA => ⟨iso.toEquiv.symm ⟨A,hA⟩,
          congrArg Subtype.val (iso.toEquiv.apply_symm_apply ⟨A,hA⟩)⟩⟩
      rw [← hR, show (f : Finset (Fin k) → Finset α) = _ from funext he]
      exact translate_range_eq_coordinateCubeVertices B e
    exact Finset.mem_image.mpr ⟨⟨B ∪ V, V⟩, mem_coordinateCubes.mpr
      ⟨Finset.subset_union_right, by simp [V], hE ▸ hED⟩, hE.symm⟩
  · intro h
    obtain ⟨⟨S,T⟩, hST, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hsub, hcard, hD⟩ := mem_coordinateCubes.mp hST
    let e : Fin k ↪ α := (T.equivFinOfCardEq hcard).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩
    have hT : univ.map e = T := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
        exact ((T.equivFinOfCardEq hcard).symm i).prop
      · intro ha
        exact Finset.mem_map.mpr ⟨T.equivFinOfCardEq hcard ⟨a,ha⟩, Finset.mem_univ _,
          congrArg Subtype.val ((T.equivFinOfCardEq hcard).symm_apply_apply ⟨a,ha⟩)⟩
    have hE := translate_range_eq_coordinateCubeVertices (S \ T) e
    rw [hT, Finset.sdiff_union_of_subset hsub] at hE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD, ⟨hE ▸ translateHypercubeIso (S \ T) e⟩⟩

private theorem coordinateCubeVertices_injOn {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) (k : ℕ) :
    Set.InjOn (fun p : Σ _ : Finset α, Finset α => coordinateCubeVertices p.1 p.2)
      (↑(coordinateCubes D k)) := by
  rintro ⟨S,T⟩ hST ⟨U,V⟩ hUV h
  obtain ⟨hTS, _, _⟩ := mem_coordinateCubes.mp hST
  obtain ⟨hVU, _, _⟩ := mem_coordinateCubes.mp hUV
  change coordinateCubeVertices S T = coordinateCubeVertices U V at h
  have htop : S = U := Finset.Subset.antisymm
    (show S ∈ coordinateCubeVertices U V from h ▸ ⟨Finset.sdiff_subset, Finset.Subset.rfl⟩).2
    (show U ∈ coordinateCubeVertices S T from h.symm ▸ ⟨Finset.sdiff_subset, Finset.Subset.rfl⟩).2
  subst U
  have hlower : S \ T = S \ V := Finset.Subset.antisymm
    (show S \ V ∈ coordinateCubeVertices S T from h.symm ▸ ⟨Finset.Subset.rfl, Finset.sdiff_subset⟩).1
    (show S \ T ∈ coordinateCubeVertices S V from h ▸ ⟨Finset.Subset.rfl, Finset.sdiff_subset⟩).1
  have hd : T = V := by
    rw [← Finset.sdiff_sdiff_eq_self hTS, ← Finset.sdiff_sdiff_eq_self hVU, hlower]
  subst V
  rfl

/-- Every induced cube is a coordinate cube, with no overcounting of
its vertex set. -/
theorem inducedHypercubes_card {α : Type*} [DecidableEq α] [Fintype α]
    (D : Set (Finset α)) (k : ℕ) :
    (inducedHypercubes D k).card = (coordinateCubes D k).card := by
  rw [inducedHypercubes_eq_coordinateCubes_image, Finset.card_image_of_injOn]
  exact coordinateCubeVertices_injOn D k

section RootedDistance

variable {α : Type*} [DecidableEq α] [Fintype α] {D : Set (Finset α)}

/-- The minimum graph distance from the root to a vertex of the cube. -/
noncomputable def inducedCubeRootDistance (root : D) (E : Set (Finset α)) : ℕ :=
  sInf {m | ∃ v : D, v.val ∈ E ∧ (booleanDownsetGraph D).dist root v = m}

theorem inducedCubeRootDistance_coordinateCube_empty (hD : DownClosed D)
    (h₀ : (∅ : Finset α) ∈ D) {S T : Finset α} (hS : S ∈ D) :
    inducedCubeRootDistance ⟨∅, h₀⟩ (coordinateCubeVertices S T) = (S \ T).card := by
  let root : D := ⟨∅, h₀⟩
  let E := coordinateCubeVertices S T
  have hd (v : D) : (booleanDownsetGraph D).dist root v = v.val.card := by
    rw [booleanDownsetGraph_dist_eq hD]
    change (⊥ ∆ v.val).card = v.val.card
    rw [bot_symmDiff]
  let V := {m | ∃ v : D, v.val ∈ E ∧ (booleanDownsetGraph D).dist root v = m}
  have hm : (S \ T).card ∈ V :=
    ⟨⟨S \ T, hD hS sdiff_subset⟩, ⟨Subset.rfl, sdiff_subset⟩, hd _⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨v, hv, he⟩ := Nat.sInf_mem (show V.Nonempty from ⟨_, hm⟩)
  rw [← he, hd]
  exact card_le_card hv.1

/-- Each induced cube contributes its dimension in the outer variable and
its minimum graph distance from the root in the inner variable. -/
noncomputable def rootedDistanceCubePolynomial (root : D) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ range (Fintype.card α + 1), ∑ E ∈ inducedHypercubes D k,
    Polynomial.X ^ k * Polynomial.C (Polynomial.X : Polynomial ℚ) ^ inducedCubeRootDistance root E

/-- For the empty-face root, the distance cube polynomial is the face
enumerator evaluated at the sum of the two variables. -/
theorem rootedDistanceCubePolynomial_empty (hD : DownClosed D) (h₀ : (∅ : Finset α) ∈ D) :
    rootedDistanceCubePolynomial (D := D) ⟨∅, h₀⟩ =
      ((faceEnumerator D).map (Polynomial.C : ℚ →+* Polynomial ℚ)).comp
        (Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℚ)) := by
  let x : Polynomial (Polynomial ℚ) := Polynomial.X
  let y : Polynomial (Polynomial ℚ) := Polynomial.C (Polynomial.X : Polynomial ℚ)
  unfold rootedDistanceCubePolynomial
  have h (k : ℕ) : (∑ E ∈ inducedHypercubes D k,
      x ^ k * y ^ inducedCubeRootDistance ⟨∅, h₀⟩ E) =
      ∑ S ∈ D.toFinset, ∑ T ∈ S.powersetCard k, x ^ k * y ^ (S.card - k) := by
    rw [inducedHypercubes_eq_coordinateCubes_image, Finset.sum_image (coordinateCubeVertices_injOn D k),
      coordinateCubes_eq_sigma hD, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
    rw [inducedCubeRootDistance_coordinateCube_empty hD h₀ (Set.mem_toFinset.mp hS),
      Finset.card_sdiff_of_subset hTS, hcard]
  change (∑ k ∈ range (Fintype.card α + 1), ∑ E ∈ inducedHypercubes D k,
    x ^ k * y ^ inducedCubeRootDistance ⟨∅, h₀⟩ E) = _
  simp_rw [h, Finset.sum_const, Finset.card_powersetCard]
  rw [Finset.sum_comm]
  simp only [faceEnumerator, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp]
  apply Finset.sum_congr rfl
  intro S _
  rw [show Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℚ) = x + y from rfl, add_pow]
  have hsub : range (S.card + 1) ⊆ range (Fintype.card α + 1) :=
    range_subset_range.mpr (Nat.succ_le_succ (Finset.card_le_univ S))
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    have hlt : S.card < k := by simpa [Finset.mem_range] using hk
    rw [Nat.choose_eq_zero_of_lt hlt, zero_nsmul])]
  apply Finset.sum_congr rfl
  intro k _
  rw [nsmul_eq_mul, mul_comm]

end RootedDistance

/-- The coefficient of degree k in the cube polynomial counts the
induced copies of the k-dimensional hypercube in the downset graph. -/
theorem inducedHypercubes_card_eq_faceEnumerator_comp_coeff
    {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (k : ℕ) :
    ((inducedHypercubes D k).card : ℚ) = ((faceEnumerator D).comp (1 + Polynomial.X)).coeff k := by
  rw [inducedHypercubes_card, coordinateCubes_card_eq_faceEnumerator_comp_coeff hD]

/-- The factorial-normalized derivative of the face enumerator gives the
number of induced cubes. -/
theorem inducedHypercubes_card_eq_iterate_derivative
    {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (k : ℕ) :
    ((inducedHypercubes D k).card : ℚ) =
      ((Polynomial.derivative^[k] (faceEnumerator D)).eval 1) / k.factorial := by
  rw [inducedHypercubes_card, ← factorial_mul_coordinateCubes_card_eq_iterate_derivative hD,
    mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)]

/-- The degree-three count can be read from the first four cube counts of
the daisy graph. -/
theorem scaleTwoRipsIntegralH3_finrank_inducedHypercubes
    {α : Type} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hmin : MinimalNonfaceSizeBound D 3) :
    (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex D))) : ℚ) =
      1 - (inducedHypercubes D 0).card + (inducedHypercubes D 1).card -
        (inducedHypercubes D 2).card + 2 * (inducedHypercubes D 3).card := by
  simp only [inducedHypercubes_card, scaleTwoRipsIntegralH3_finrank_coordinateCubes hD hne hmin]

end DaisyRips
