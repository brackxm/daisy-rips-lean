/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CyclicFlatMatching
import DaisyRips.Matroid.GInvariant
import Mathlib.Data.Fintype.Vector

/-!
# The G-invariant from the cyclic-flat configuration

Count orderings of spanning subsets by their rank sequences. After removing the
last element, the prefix spans a flat. The number of ways to append the last
element depends only on the prefix length and the size and rank of that flat.
-/

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private abbrev OrderingElements {α : Type*} (l : List α) : Set α :=
  ↑l.toFinset

private abbrev SpanningOrdering {α : Type*} (M : Matroid α) (s : List ℕ) :=
  {l : List α // l.Nodup ∧ OrderingElements l ⊆ M.E ∧
    M.closure (OrderingElements l) = M.E ∧ matroidRankSequence M l = s}

/-- Orderings of spanning subsets that realize a prescribed rank sequence. -/
def matroidSpanningSequenceCount {α : Type*} (M : Matroid α) (s : List ℕ) : ℕ :=
  Nat.card (SpanningOrdering M s)

private theorem spanningOrdering_length {α : Type*} {M : Matroid α} {s : List ℕ}
    (l : SpanningOrdering M s) : l.val.length = s.length :=
  (matroidRankSequence_length M l.val).symm.trans (congrArg List.length l.prop.2.2.2)

private instance spanningOrdering_finite {α : Type*} [Finite α] (M : Matroid α) (s : List ℕ) :
    Finite (SpanningOrdering M s) := by
  let f : SpanningOrdering M s → List.Vector α s.length :=
    fun l => ⟨l.val, spanningOrdering_length l⟩
  apply Finite.of_injective f
  intro l l' h
  exact Subtype.ext (congrArg (fun v : List.Vector α s.length => v.val) h)

private theorem orderingElements_append {α : Type*} (l : List α) (a : α) :
    OrderingElements (l ++ [a]) = insert a (OrderingElements l) := by
  change ((l ++ [a]).toFinset : Set α) = insert a (l.toFinset : Set α)
  simp [List.toFinset_append]

private theorem rankSequence_restrict {α : Type*} (M : Matroid α) {X : Set α}
    {l : List α} (hl : OrderingElements l ⊆ X) :
    matroidRankSequence (M ↾ X) l = matroidRankSequence M l := by
  have hr (k : ℕ) :
      matroidFinsetRank (M ↾ X) (matroidOrderingPrefix l k) =
        matroidFinsetRank M (matroidOrderingPrefix l k) := by
    apply congrArg ENat.toNat
    apply M.restrict_eRk_eq
    intro x hx
    apply hl
    exact List.mem_toFinset.mpr ((List.take_sublist k l).subset (List.mem_toFinset.mp hx))
  simp only [matroidRankSequence, hr]

private theorem rankSequence_append {α : Type*} (M : Matroid α) (l : List α) (a : α) :
    matroidRankSequence M (l ++ [a]) = matroidRankSequence M l ++
      [matroidFinsetRank M (l ++ [a]).toFinset - matroidFinsetRank M l.toFinset] := by
  have hp (k : ℕ) (hk : k ≤ l.length) :
      matroidOrderingPrefix (l ++ [a]) k = matroidOrderingPrefix l k := by
    simp [matroidOrderingPrefix, List.take_append_of_le_length hk]
  unfold matroidRankSequence
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have h := List.mem_range.mp hk
    rw [hp k h.le, hp (k + 1) h]
  · have hfull : (l ++ [a]).length ≤ l.length + 1 := by simp
    simp [matroidOrderingPrefix, List.take_append_of_le_length (Nat.le_refl l.length),
      List.take_of_length_le hfull]

private abbrev SpanningExtension {α : Type*} (M : Matroid α) (l : List α) (d : ℕ) :=
  {a : α // a ∈ M.E ∧ a ∉ l ∧ M.closure (insert a (OrderingElements l)) = M.E ∧
    M.eRank.toNat - matroidFinsetRank M l.toFinset = d}

private theorem spanningExtension_conditions {α : Type*} (M : Matroid α) (l : List α)
    (a : α) (d : ℕ) :
    (M.closure (insert a (OrderingElements l)) = M.E ∧
      M.eRank.toNat - matroidFinsetRank M l.toFinset = d) ↔
      (M.closure (OrderingElements (l ++ [a])) = M.E ∧
        matroidRankSequence M (l ++ [a]) = matroidRankSequence M l ++ [d]) := by
  have hr (h : M.closure (insert a (OrderingElements l)) = M.E) :
      matroidFinsetRank M (l ++ [a]).toFinset = M.eRank.toNat := by
    change (M.eRk (OrderingElements (l ++ [a]))).toNat = _
    rw [orderingElements_append, ← M.eRk_closure_eq, h, M.eRk_ground]
  rw [orderingElements_append, rankSequence_append]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨hc, by rw [hr hc, hd]⟩
  · rintro ⟨hc, hd⟩
    rw [hr hc] at hd
    exact ⟨hc, List.cons.inj (List.append_cancel_left hd) |>.1⟩

private theorem spanningOrdering_restrict_closure {α : Type*} (M : Matroid α) {s : List ℕ}
    (X : {X : Set α // M.IsFlat X}) (l : SpanningOrdering (M ↾ X.val) s) :
    M.closure (OrderingElements l.val) = X.val := by
  have hl : OrderingElements l.val ⊆ X.val := l.prop.2.1
  have hX := l.prop.2.2.1
  change (M ↾ X.val).closure (OrderingElements l.val) = X.val at hX
  rw [M.restrict_closure_eq hl X.prop.subset_ground,
    Set.inter_eq_self_of_subset_left ((M.closure_mono hl).trans_eq X.prop.closure)] at hX
  exact hX

private def spanningOrdering_append_equiv {α : Type*} (M : Matroid α) (s : List ℕ) (d : ℕ) :
    SpanningOrdering M (s ++ [d]) ≃
      Σ X : {X : Set α // M.IsFlat X},
        Σ l : SpanningOrdering (M ↾ X.val) s, SpanningExtension M l.val d := by
  let assemble (X : {X : Set α // M.IsFlat X}) (l : SpanningOrdering (M ↾ X.val) s)
      (a : SpanningExtension M l.val d) : SpanningOrdering M (s ++ [d]) := by
    have hl : OrderingElements l.val ⊆ X.val := l.prop.2.1
    have hs : matroidRankSequence M l.val = s :=
      (rankSequence_restrict M hl).symm.trans l.prop.2.2.2
    have h := (spanningExtension_conditions M l.val a.val d).mp a.prop.2.2
    refine ⟨l.val ++ [a.val], ?_, ?_, h.1, h.2.trans (by rw [hs])⟩
    · rw [List.nodup_append]
      exact ⟨l.prop.1, by simp, fun x hx y hy hxy =>
        a.prop.2.1 ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
    · rw [orderingElements_append]
      exact Set.insert_subset_iff.mpr ⟨a.prop.1, hl.trans X.prop.subset_ground⟩
  have split (p : SpanningOrdering M (s ++ [d])) : p.val ≠ [] := by
    have h := spanningOrdering_length p
    intro he
    simp [he] at h
  let dismantle (p : SpanningOrdering M (s ++ [d])) :
      Σ X : {X : Set α // M.IsFlat X},
        Σ l : SpanningOrdering (M ↾ X.val) s, SpanningExtension M l.val d := by
    let l := p.val.dropLast
    let a := p.val.getLast (split p)
    have hpa : l ++ [a] = p.val := List.dropLast_append_getLast (split p)
    have hp := p.prop
    rw [← hpa] at hp
    obtain ⟨hn, hg, hc, hr⟩ := hp
    have hnot : a ∉ l := fun ha => (List.disjoint_of_nodup_append hn) ha (by simp)
    rw [orderingElements_append] at hg
    have ha := hg (Set.mem_insert _ _)
    have hlS := (Set.subset_insert a (OrderingElements l)).trans hg
    let X := M.closure (OrderingElements l)
    have hlX : OrderingElements l ⊆ X := M.subset_closure _ hlS
    have hX : M.IsFlat X := M.isFlat_closure _
    have hr' := congrArg (List.take l.length) hr
    rw [rankSequence_append] at hr'
    have hlen : l.length = s.length := by
      have h := spanningOrdering_length p
      rw [← hpa] at h
      simpa using h
    have hlr : matroidRankSequence M l = s := by
      have ht (q t : List ℕ) (hq : q.length = l.length) : (q ++ t).take l.length = q := by
        rw [← hq, List.take_append_of_le_length le_rfl, List.take_length]
      rw [ht _ _ (matroidRankSequence_length M l), ht _ _ hlen.symm] at hr'
      exact hr'
    refine ⟨⟨X, hX⟩, ⟨l, (List.nodup_append.mp hn).1, hlX, ?_, ?_⟩, ⟨a, ha, hnot, ?_⟩⟩
    · rw [M.restrict_closure_eq hlX hX.subset_ground, Matroid.restrict_ground_eq, Set.inter_self]
    · exact (rankSequence_restrict M hlX).trans hlr
    · exact (spanningExtension_conditions M l a d).mpr ⟨hc, hr.trans (by rw [hlr])⟩
  let f : (Σ X : {X : Set α // M.IsFlat X},
      Σ l : SpanningOrdering (M ↾ X.val) s, SpanningExtension M l.val d) →
      SpanningOrdering M (s ++ [d]) := fun x => assemble x.1 x.2.1 x.2.2
  have hf : Function.Injective f := by
    rintro ⟨X, l, a⟩ ⟨Y, l', a'⟩ h
    have he := congrArg Subtype.val h
    change l.val ++ [a.val] = l'.val ++ [a'.val] at he
    have hlist : l.val = l'.val := by simpa using congrArg List.dropLast he
    have hbase : X = Y := Subtype.ext ((spanningOrdering_restrict_closure M X l).symm.trans
      ((congrArg (fun t => M.closure (OrderingElements t)) hlist).trans (spanningOrdering_restrict_closure M Y l')))
    subst Y
    have hl : l = l' := Subtype.ext hlist
    subst l'
    have ha : a = a' := Subtype.ext (List.cons.inj (List.append_cancel_left he)).1
    subst a'
    rfl
  have hleft : Function.LeftInverse f dismantle := by
    intro p
    apply Subtype.ext
    change p.val.dropLast ++ [p.val.getLast (split p)] = p.val
    exact List.dropLast_append_getLast (split p)
  exact ⟨dismantle, f, hleft, fun x => hf (hleft (f x))⟩

/-- Number of last-element choices for a prefix spanning `X`, with length
`m` and desired final rank increment `d`. -/
def matroidSpanningExtensionWeight {α : Type*} (M : Matroid α) (X : Set α) (m d : ℕ) : ℕ :=
  if X.ncard = M.E.ncard then
    if d = 0 then M.E.ncard - m else 0
  else if (M ↾ X).eRank.toNat + 1 = M.eRank.toNat ∧ d = 1 then
    M.E.ncard - X.ncard
  else 0

private theorem card_where {α : Type*} (S : Set α) (P : Prop) :
    Nat.card {a // a ∈ S ∧ P} = if P then S.ncard else 0 := by
  by_cases h : P
  · rw [ite_eq_left h, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_left h)
  · rw [ite_eq_right h]
    have : IsEmpty {a // a ∈ S ∧ P} := ⟨fun a => h a.prop.2⟩
    exact Nat.card_of_isEmpty

private theorem spanningExtension_card {α : Type*} [Fintype α] (M : Matroid α)
    (X : {X : Set α // M.IsFlat X}) {s : List ℕ}
    (l : SpanningOrdering (M ↾ X.val) s) (d : ℕ) :
    Nat.card (SpanningExtension M l.val d) =
      matroidSpanningExtensionWeight M X.val s.length d := by
  let L := OrderingElements l.val
  have hl : L ⊆ X.val := l.prop.2.1
  have hc : M.closure L = X.val := spanningOrdering_restrict_closure M X l
  have hL : L.ncard = s.length := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup l.prop.1, spanningOrdering_length l]
  have hr : matroidFinsetRank M l.val.toFinset = (M ↾ X.val).eRank.toNat := by
    change (M.eRk L).toNat = (M.eRk X.val).toNat
    rw [← M.eRk_closure_eq L, hc]
  have hX (a : α) : M.closure (insert a L) = M.closure (insert a X.val) :=
    M.closure_insert_congr_right (hc.trans X.prop.closure.symm)
  have he : X.val.ncard = M.E.ncard ↔ X.val = M.E :=
    ⟨fun h => Set.eq_of_subset_of_ncard_le X.prop.subset_ground h.ge, congrArg Set.ncard⟩
  unfold matroidSpanningExtensionWeight
  by_cases hg : X.val = M.E
  · rw [ite_eq_left (he.mpr hg)]
    have hcard : Nat.card (SpanningExtension M l.val d) =
        Nat.card {a // a ∈ M.E \ L ∧ d = 0} := by
      apply Nat.card_congr (Equiv.subtypeEquivRight _)
      intro a
      change a ∈ M.E ∧ a ∉ l.val ∧ M.closure (insert a L) = M.E ∧
        M.eRank.toNat - matroidFinsetRank M l.val.toFinset = d ↔ _
      have hr' : (M ↾ X.val).eRank.toNat = M.eRank.toNat :=
        congrArg (fun U : Set α => (M ↾ U).eRank.toNat) hg |>.trans
          (by rw [Matroid.restrict_ground_eq_self])
      have hcl : M.closure (insert a L) = M.closure (insert a M.E) :=
        (hX a).trans (congrArg (fun U : Set α => M.closure (insert a U)) hg)
      rw [hr, hr', hcl, Nat.sub_self]
      have hmem : a ∈ L ↔ a ∈ l.val := List.mem_toFinset
      rw [Set.mem_sdiff, hmem]
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2.symm⟩, fun h => ⟨h.1.1, h.1.2,
        by rw [Set.insert_eq_of_mem h.1.1, M.closure_ground], h.2.symm⟩⟩
    have hn := Set.ncard_sdiff_add_ncard_of_subset (hl.trans X.prop.subset_ground)
      (Set.toFinite M.E)
    rw [hcard, card_where, show (M.E \ L).ncard = M.E.ncard - s.length by omega]
    by_cases hd : d = 0 <;> simp [hd]
  · rw [ite_eq_right (fun h => hg (he.mp h))]
    have hcard : Nat.card (SpanningExtension M l.val d) = Nat.card {a //
        a ∈ M.E \ X.val ∧ ((M ↾ X.val).eRank.toNat + 1 = M.eRank.toNat ∧ d = 1)} := by
      apply Nat.card_congr (Equiv.subtypeEquivRight _)
      intro a
      change a ∈ M.E ∧ a ∉ l.val ∧ M.closure (insert a L) = M.E ∧
        M.eRank.toNat - matroidFinsetRank M l.val.toFinset = d ↔ _
      rw [hr, hX]
      have hin (ha : a ∈ X.val) : M.closure (insert a X.val) ≠ M.E := by
        rwa [Set.insert_eq_of_mem ha, X.prop.closure]
      have hout (ha : a ∈ M.E \ X.val) :
          M.closure (insert a X.val) = M.E ↔ (M ↾ X.val).eRank.toNat + 1 = M.eRank.toNat := by
        have hsub := Set.insert_subset_iff.mpr ⟨ha.1, X.prop.subset_ground⟩
        have hrank : M.eRk (insert a X.val) = M.eRk X.val + 1 :=
          M.eRk_insert_eq_add_one (by rwa [X.prop.closure])
        have he : M.closure (insert a X.val) = M.E ↔ M.eRk (insert a X.val) = M.eRank := by
          rw [← Matroid.spanning_iff_closure_eq hsub]
          exact ⟨Matroid.Spanning.eRk_eq, fun h => (Matroid.spanning_iff_eRk_le hsub).mpr h.ge⟩
        rw [he, hrank, ← M.eRank_restrict, ← matroidRank_natCast (M ↾ X.val), ← matroidRank_natCast M]
        norm_cast
      constructor
      · intro h
        have ha : a ∈ M.E \ X.val := ⟨h.1, fun hmem => hin hmem h.2.2.1⟩
        have hstep := (hout ha).mp h.2.2.1
        exact ⟨ha, hstep, by have := h.2.2.2; omega⟩
      · rintro ⟨ha, he, hd⟩
        exact ⟨ha.1, fun haL => ha.2 (hl (List.mem_toFinset.mpr haL)), (hout ha).mpr he, by omega⟩
    have hn := Set.ncard_sdiff_add_ncard_of_subset X.prop.subset_ground (Set.toFinite M.E)
    rw [hcard, card_where, show (M.E \ X.val).ncard = M.E.ncard - X.val.ncard by omega]
    by_cases hd : (M ↾ X.val).eRank.toNat + 1 = M.eRank.toNat ∧ d = 1
    · simp only [hd]
    · simp only [hd, ite_false]

/-- Count a spanning ordering by the flat spanned before its final step. -/
theorem matroidSpanningSequenceCount_append {α : Type*} [Fintype α]
    (M : Matroid α) (s : List ℕ) (d : ℕ) :
    matroidSpanningSequenceCount M (s ++ [d]) = ∑ X : {X : Set α // M.IsFlat X},
      matroidSpanningSequenceCount (M ↾ X.val) s *
        matroidSpanningExtensionWeight M X.val s.length d := by
  change Nat.card (SpanningOrdering M (s ++ [d])) = _
  rw [Nat.card_congr (spanningOrdering_append_equiv M s d), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro X _
  let : Fintype (SpanningOrdering (M ↾ X.val) s) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  simp only [spanningExtension_card M X]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

private theorem spanningSequenceCount_nil {α : Type*} [Fintype α] (M : Matroid α) :
    matroidSpanningSequenceCount M [] = if M.eRank = 0 then 1 else 0 := by
  have h : M.closure ∅ = M.E ↔ M.eRank = 0 := by
    rw [← Matroid.spanning_iff_closure_eq (Set.empty_subset _),
      Matroid.spanning_iff_eRk_le (Set.empty_subset _), Matroid.eRk_empty, nonpos_iff_eq_zero]
  have hnil (l : SpanningOrdering M []) : l.val = [] :=
    List.eq_nil_of_length_eq_zero (spanningOrdering_length l)
  have hn : ∀ l : SpanningOrdering M [], M.eRank = 0 := by
    intro l
    apply h.mp
    have hc := l.prop.2.2.1
    rw [hnil l] at hc
    simpa using hc
  change Nat.card (SpanningOrdering M []) = _
  by_cases hr : M.eRank = 0
  · rw [ite_eq_left hr, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun l l' => Subtype.ext ((hnil l).trans (hnil l').symm)⟩,
      ⟨⟨[], by simp [matroidRankSequence, h.mpr hr]⟩⟩⟩
  · rw [ite_eq_right hr]
    have : IsEmpty (SpanningOrdering M []) := ⟨fun l => hr (hn l)⟩
    exact Nat.card_of_isEmpty

/-- The configuration determines rank-sequence counts for all spanning subsets. -/
theorem MatroidCyclicFlatConfigIso.spanningSequenceCount_eq {α β : Type*}
    [Fintype α] [Fintype β] {M : Matroid α} {N : Matroid β}
    (e : MatroidCyclicFlatConfigIso M N) (s : List ℕ) :
    matroidSpanningSequenceCount M s = matroidSpanningSequenceCount N s := by
  revert M N
  induction s using List.reverseRecOn with
  | nil =>
    intro M N e
    rw [spanningSequenceCount_nil, spanningSequenceCount_nil, e.eRank_eq]
  | append_singleton s d ih =>
    intro M N e
    obtain ⟨i, hi⟩ := e.exists_flatEquiv
    rw [matroidSpanningSequenceCount_append, matroidSpanningSequenceCount_append]
    apply Fintype.sum_equiv i
    intro X
    obtain ⟨hx, ⟨eX⟩⟩ := hi X
    rw [ih eX]
    unfold matroidSpanningExtensionWeight
    rw [show X.val.ncard = (i X).val.ncard from congrArg ENat.toNat hx,
      show M.E.ncard = N.E.ncard from congrArg ENat.toNat e.ground_card_eq,
      eX.eRank_eq, e.eRank_eq]

private theorem matroidGInvariant_eq_spanningSequenceCount {α : Type*} [Fintype α]
    (M : Matroid α) (s : List ℕ) :
    matroidGInvariant M s = if s.length = M.E.ncard then matroidSpanningSequenceCount M s else 0 := by
  rw [matroidGInvariant_apply_eq_card]
  by_cases h : s.length = M.E.ncard
  · rw [ite_eq_left h]
    apply Nat.card_congr (Equiv.subtypeEquivRight _)
    intro l
    refine ⟨fun hl => ⟨hl.1, hl.2.1.le, ?_, hl.2.2⟩, ?_⟩
    · change M.closure (l.toFinset : Set α) = M.E
      rw [hl.2.1, M.closure_ground]
    rintro ⟨hn, hs, _, hr⟩
    have hL : (OrderingElements l).ncard = s.length := by
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, ← matroidRankSequence_length M l, hr]
    exact ⟨hn, Set.eq_of_subset_of_ncard_le hs (hL.trans h).ge, hr⟩
  · rw [ite_eq_right h]
    have : IsEmpty {l : List α // l.Nodup ∧ OrderingElements l = M.E ∧ matroidRankSequence M l = s} :=
      ⟨fun l => h (by
        have hlength : s.length = l.val.length :=
          (congrArg List.length l.prop.2.2).symm.trans (matroidRankSequence_length M l.val)
        have hL : (OrderingElements l.val).ncard = l.val.length :=
          (Set.ncard_coe_finset _).trans (List.toFinset_card_of_nodup l.prop.1)
        exact hlength.trans (hL.symm.trans (congrArg Set.ncard l.prop.2.1)))⟩
    exact Nat.card_of_isEmpty

/-- The cyclic-flat configuration and ground size determine Derksen's G-invariant. -/
theorem MatroidCyclicFlatConfigIso.GInvariant_eq {α β : Type*} [Fintype α] [Fintype β]
    {M : Matroid α} {N : Matroid β} (e : MatroidCyclicFlatConfigIso M N) :
    matroidGInvariant M = matroidGInvariant N := by
  ext s
  rw [matroidGInvariant_eq_spanningSequenceCount, matroidGInvariant_eq_spanningSequenceCount,
    show M.E.ncard = N.E.ncard from congrArg ENat.toNat e.ground_card_eq, e.spanningSequenceCount_eq]

/-- The configuration determines the G-invariant on finite ground, even
when the ambient types are infinite. -/
theorem MatroidCyclicFlatConfigIso.finiteMatroidGInvariant_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidCyclicFlatConfigIso M N) :
    finiteMatroidGInvariant M = finiteMatroidGInvariant N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact ((matroidCyclicFlatConfigIso_restrictSubtype M).trans
    (e.trans (matroidCyclicFlatConfigIso_restrictSubtype N).symm)).GInvariant_eq

/-- Cyclic-flat configurations determine the chain Tutte polynomial at every level. -/
theorem MatroidCyclicFlatConfigIso.finiteMatroidChainTutte_eq {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidCyclicFlatConfigIso M N)
    (k : ℕ) : finiteMatroidChainTutte M k = finiteMatroidChainTutte N k :=
  finiteMatroidChainTutte_eq_of_GInvariant_eq M N e.finiteMatroidGInvariant_eq k

/-- Cyclic-flat configurations determine the scale-two Rips sphere count. -/
theorem MatroidCyclicFlatConfigIso.finiteMatroidSphereCount_eq {α β : Type}
    {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (e : MatroidCyclicFlatConfigIso M N) :
    finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  finiteMatroidSphereCount_eq_of_GInvariant_eq M N e.finiteMatroidGInvariant_eq

end

end DaisyRips
