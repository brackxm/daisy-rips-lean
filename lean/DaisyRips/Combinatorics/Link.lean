/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Core
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Finset Set
open SimpleGraph

open scoped symmDiff

namespace DaisyRips

/-- The coordinate set represented by an auxiliary vertex.  The extra vertex `none`
represents no coordinate, while `some i` represents coordinate `i`. -/
def optionBits {α : Type*} [DecidableEq α] : Option α → Finset α
  | none => ∅
  | some i => {i}

/-- The one- or two-element coordinate set represented by an edge of the auxiliary graph. -/
def edgeBits {α : Type*} [DecidableEq α] (e : Sym2 (Option α)) : Finset α :=
  Sym2.lift ⟨fun a b => optionBits a ∪ optionBits b, by
    intro a b
    exact Finset.union_comm _ _⟩ e

@[simp]
theorem edgeBits_mk {α : Type*} [DecidableEq α] (a b : Option α) :
    edgeBits s(a, b) = optionBits a ∪ optionBits b := by
  simp [edgeBits]

/-- Decode a set of flipped coordinates relative to the base vertex `S`. -/
def decode {α : Type*} [DecidableEq α] (S A : Finset α) : Finset α :=
  S ∆ A

@[simp]
theorem decode_symmDiff_base {α : Type*} [DecidableEq α] (S A : Finset α) :
    decode S A ∆ S = A := by
  simp [decode]

@[simp]
theorem base_symmDiff_decode {α : Type*} [DecidableEq α] (S A : Finset α) :
    S ∆ decode S A = A := by
  simp [decode]

/-- Translating both vertices by the same Boolean vector preserves symmetric difference. -/
theorem decode_symmDiff_decode {α : Type*} [DecidableEq α]
    (S A B : Finset α) :
    decode S A ∆ decode S B = A ∆ B := by
  unfold decode
  rw [symmDiff_assoc, symmDiff_left_comm S A (S ∆ B), symmDiff_symmDiff_cancel_left]

/-- The largest flipped coordinate (for the fixed coordinate order) lies in `S`.
This is exactly the statement that `S ∆ A` is earlier than `S` in binary order. -/
def HasTopIn {α : Type*} [LinearOrder α] (S A : Finset α) : Prop :=
  ∃ m, m ∈ A ∧ m ∈ S ∧ ∀ x ∈ A, x ≤ m

/-- Removing a subset of `S` by symmetric difference stays inside `S`. -/
theorem symmDiff_subset_left_of_subset {α : Type*} [DecidableEq α]
    {S A : Finset α} (hAS : A ⊆ S) :
    S ∆ A ⊆ S := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  rcases hx with hx | hx
  · exact hx.1
  · exact (hx.2 (hAS hx.1)).elim

/-- Every auxiliary edge encodes exactly one or exactly two coordinates. -/
theorem edgeBits_card_one_or_two {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e : (auxGraph D S).edgeSet) :
    (edgeBits (e : Sym2 (Option α))).card = 1 ∨
      (edgeBits (e : Sym2 (Option α))).card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
      change auxAdj D S a b at he
      cases a with
      | none =>
          cases b with
          | none =>
              have : False := by simp [auxAdj] at he
              exact this.elim
          | some j =>
              left
              simp [edgeBits, optionBits]
      | some i =>
          cases b with
          | none =>
              left
              simp [edgeBits, optionBits]
          | some j =>
              change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at he
              right
              simpa [edgeBits, optionBits] using (Finset.card_pair he.1)

/-- In particular, the coordinate set represented by an auxiliary edge is nonempty. -/
theorem edgeBits_nonempty {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e : (auxGraph D S).edgeSet) :
    (edgeBits (e : Sym2 (Option α))).Nonempty := by
  rw [← Finset.card_pos]
  rcases edgeBits_card_one_or_two e with h | h <;> omega

/-- The coordinate set represented by an auxiliary edge has its maximum coordinate in `S`. -/
theorem auxEdge_hasTopIn {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e : (auxGraph D S).edgeSet) :
    HasTopIn S (edgeBits (e : Sym2 (Option α))) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
      change auxAdj D S a b at he
      cases a with
      | none =>
          cases b with
          | none =>
              have : False := by simp [auxAdj] at he
              exact this.elim
          | some j =>
              change j ∈ S at he
              refine ⟨j, ?_, he, ?_⟩
              · simp [edgeBits, optionBits]
              · intro x hx
                have hx' : x = j := by
                  simpa [edgeBits, optionBits] using hx
                simp [hx']
      | some i =>
          cases b with
          | none =>
              change i ∈ S at he
              refine ⟨i, ?_, he, ?_⟩
              · simp [edgeBits, optionBits]
              · intro x hx
                have hx' : x = i := by
                  simpa [edgeBits, optionBits] using hx
                simp [hx']
          | some j =>
              change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at he
              refine ⟨max i j, ?_, he.2.1, ?_⟩
              · rcases le_total i j with hij | hji
                · simp [edgeBits, optionBits, max_eq_right hij]
                · simp [edgeBits, optionBits, max_eq_left hji]
              · intro x hx
                have hx' : x = i ∨ x = j := by
                  simpa [edgeBits, optionBits] using hx
                rcases hx' with rfl | rfl
                · exact le_max_left _ _
                · exact le_max_right _ _

/-- Decoding any auxiliary edge produces another member of the downset. -/
theorem decode_auxEdge_mem {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D)
    (e : (auxGraph D S).edgeSet) :
    decode S (edgeBits (e : Sym2 (Option α))) ∈ D := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
      change auxAdj D S a b at he
      cases a with
      | none =>
          cases b with
          | none =>
              have : False := by simp [auxAdj] at he
              exact this.elim
          | some j =>
              change j ∈ S at he
              have hsub : S ∆ ({j} : Finset α) ⊆ S :=
                symmDiff_subset_left_of_subset (by simpa using he)
              simpa [decode, edgeBits, optionBits] using hdown hS hsub
      | some i =>
          cases b with
          | none =>
              change i ∈ S at he
              have hsub : S ∆ ({i} : Finset α) ⊆ S :=
                symmDiff_subset_left_of_subset (by simpa using he)
              simpa [decode, edgeBits, optionBits] using hdown hS hsub
          | some j =>
              change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at he
              simpa [decode, edgeBits, optionBits] using he.2.2

/-- A nonempty flip set never decodes back to the base vertex. -/
theorem decode_ne_base_of_nonempty {α : Type*} [DecidableEq α]
    {S A : Finset α} (hA : A.Nonempty) :
    decode S A ≠ S := by
  intro h
  have h' := congrArg (fun T : Finset α => S ∆ T) h
  have hzero : A = ∅ := by
    simpa [decode] using h'
  exact hA.ne_empty hzero

/-- The decoded vertex of an auxiliary edge is different from the base vertex. -/
theorem decode_auxEdge_ne {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e : (auxGraph D S).edgeSet) :
    decode S (edgeBits (e : Sym2 (Option α))) ≠ S :=
  decode_ne_base_of_nonempty (edgeBits_nonempty e)

/-- The decoded vertex lies at Hamming distance at most two from the base. -/
theorem decode_auxEdge_dist_le_two {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e : (auxGraph D S).edgeSet) :
    (decode S (edgeBits (e : Sym2 (Option α))) ∆ S).card ≤ 2 := by
  rw [decode_symmDiff_base]
  rcases edgeBits_card_one_or_two e with h | h <;> omega

/-- Predicate defining the vertices of the earlier scale-two link of `S`.

The last condition is the binary-order condition: among the flipped coordinates,
the largest one is a `1` of `S`, so the new bitstring precedes `S`. -/
def IsEarlierLinkVertex {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S T : Finset α) : Prop :=
  T ∈ D ∧ T ≠ S ∧ (T ∆ S).card ≤ 2 ∧ HasTopIn S (T ∆ S)

/-- The type of vertices in the earlier scale-two link. -/
abbrev EarlierLinkVertex {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :=
  {T : Finset α // IsEarlierLinkVertex D S T}

/-- Every auxiliary edge canonically decodes to an earlier link vertex. -/
def decodeAuxEdge {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    (auxGraph D S).edgeSet → EarlierLinkVertex D S :=
  fun e =>
    ⟨decode S (edgeBits (e : Sym2 (Option α))),
      ⟨decode_auxEdge_mem hdown hS e,
       decode_auxEdge_ne e,
       decode_auxEdge_dist_le_two e,
       by
         rw [decode_symmDiff_base]
         exact auxEdge_hasTopIn e⟩⟩

/-- A useful characterization of the underlying set of a decoded edge. -/
@[simp]
theorem decodeAuxEdge_val {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D)
    (e : (auxGraph D S).edgeSet) :
    (decodeAuxEdge hdown hS e : Finset α) =
      decode S (edgeBits (e : Sym2 (Option α))) := rfl

/-- Two decoded auxiliary edges have symmetric difference equal to the symmetric
difference of their coordinate labels.  This is the metric identity behind the
line-graph model of the link. -/
theorem decodeAuxEdge_symmDiff {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D)
    (e f : (auxGraph D S).edgeSet) :
    ((decodeAuxEdge hdown hS e : Finset α) ∆
      (decodeAuxEdge hdown hS f : Finset α)) =
      edgeBits (e : Sym2 (Option α)) ∆ edgeBits (f : Sym2 (Option α)) := by
  simp only [decodeAuxEdge_val]
  exact decode_symmDiff_decode _ _ _


/-- The flip set of an earlier link vertex is nonempty. -/
theorem earlierLink_flip_nonempty {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (T : EarlierLinkVertex D S) :
    ((T : Finset α) ∆ S).Nonempty := by
  rw [Finset.symmDiff_nonempty]
  exact T.property.2.1

/-- Since an earlier link vertex is distinct from `S` and lies at distance at most two,
its flip set has cardinality one or two. -/
theorem earlierLink_flip_card_one_or_two {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (T : EarlierLinkVertex D S) :
    (((T : Finset α) ∆ S).card = 1) ∨ (((T : Finset α) ∆ S).card = 2) := by
  have hpos : 0 < ((T : Finset α) ∆ S).card :=
    Finset.card_pos.mpr (earlierLink_flip_nonempty T)
  have hle : ((T : Finset α) ∆ S).card ≤ 2 := T.property.2.2.1
  omega

/-- Translating the flip set of a vertex back from the base recovers the vertex. -/
theorem decode_flipSet {α : Type*} [DecidableEq α] (S T : Finset α) :
    decode S (T ∆ S) = T := by
  unfold decode
  rw [symmDiff_comm T S]
  exact symmDiff_symmDiff_cancel_left S T

/-- Every earlier scale-two link vertex arises from an edge of the auxiliary graph.
Together with `decodeAuxEdge`, this is the surjectivity half of the desired vertex
identification between the link and the line graph. -/
theorem decodeAuxEdge_surjective {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    Function.Surjective (decodeAuxEdge hdown hS) := by
  rintro ⟨T, hT⟩
  let A : Finset α := T ∆ S
  have hA_mem : A.Nonempty := by
    dsimp [A]
    rw [Finset.symmDiff_nonempty]
    exact hT.2.1
  have hA_le : A.card ≤ 2 := by
    simpa [A] using hT.2.2.1
  have hA_cases : A.card = 1 ∨ A.card = 2 := by
    have hpos : 0 < A.card := Finset.card_pos.mpr hA_mem
    omega
  have htop : HasTopIn S A := by
    simpa [A] using hT.2.2.2
  have hdecode : decode S A = T := by
    simpa [A] using decode_flipSet S T

  rcases hA_cases with hA1 | hA2
  · obtain ⟨i, hAi⟩ := Finset.card_eq_one.mp hA1
    rcases htop with ⟨m, hmA, hmS, hmTop⟩
    have hmi : m = i := by
      simpa [hAi] using hmA
    have hiS : i ∈ S := by
      simpa [hmi] using hmS
    let e : (auxGraph D S).edgeSet :=
      ⟨s(none, some i), by
        change auxAdj D S none (some i)
        exact hiS⟩
    refine ⟨e, ?_⟩
    apply Subtype.ext
    change decode S (edgeBits (e : Sym2 (Option α))) = T
    simpa [e, edgeBits, optionBits, hAi] using hdecode

  · obtain ⟨i, j, hij, hAij⟩ := Finset.card_eq_two.mp hA2
    rcases htop with ⟨m, hmA, hmS, hmTop⟩
    have hmij : m = i ∨ m = j := by
      simpa [hAij] using hmA
    have hmaxS : max i j ∈ S := by
      rcases hmij with hmi | hmj
      · subst m
        have hji : j ≤ i := hmTop j (by simp [hAij])
        simpa [max_eq_left hji] using hmS
      · subst m
        have hij_le : i ≤ j := hmTop i (by simp [hAij])
        simpa [max_eq_right hij_le] using hmS
    have hpairD : (S ∆ {i, j}) ∈ D := by
      have heq : S ∆ {i, j} = T := by
        calc
          S ∆ {i, j} = S ∆ A := by rw [hAij]
          _ = T := hdecode
      rw [heq]
      exact hT.1
    let e : (auxGraph D S).edgeSet :=
      ⟨s(some i, some j), by
        change auxAdj D S (some i) (some j)
        exact ⟨hij, hmaxS, hpairD⟩⟩
    refine ⟨e, ?_⟩
    apply Subtype.ext
    change decode S (edgeBits (e : Sym2 (Option α))) = T
    simpa [e, edgeBits, optionBits, hAij] using hdecode



/-- Membership of an ordinary coordinate endpoint is read off directly from `edgeBits`. -/
theorem some_mem_edge_iff_mem_edgeBits {α : Type*} [DecidableEq α]
    (e : Sym2 (Option α)) (i : α) :
    some i ∈ e ↔ i ∈ edgeBits e := by
  induction e using Sym2.inductionOn with
  | hf a b =>
      cases a <;> cases b <;> simp [edgeBits, optionBits]

/-- For an actual auxiliary edge, the special endpoint `none` occurs exactly for
a one-coordinate flip. -/
theorem none_mem_auxEdge_iff_card_edgeBits_eq_one {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e : (auxGraph D S).edgeSet) :
    none ∈ (e : Sym2 (Option α)) ↔
      (edgeBits (e : Sym2 (Option α))).card = 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
      change auxAdj D S a b at he
      cases a with
      | none =>
          cases b with
          | none =>
              have : False := by simp [auxAdj] at he
              exact this.elim
          | some j =>
              simp [edgeBits, optionBits]
      | some i =>
          cases b with
          | none =>
              simp [edgeBits, optionBits]
          | some j =>
              change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at he
              have hcard : ({i, j} : Finset α).card = 2 := Finset.card_pair he.1
              simp [edgeBits, optionBits, hcard]

/-- On auxiliary edges, `edgeBits` loses no information.  The reason is that a
one-element coordinate set uniquely indicates an edge through the special vertex
`none`, while a two-element coordinate set is itself the unordered pair of endpoints. -/
theorem edgeBits_injective_aux {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} :
    Function.Injective
      (fun e : (auxGraph D S).edgeSet => edgeBits (e : Sym2 (Option α))) := by
  intro e f hbits
  change edgeBits (e : Sym2 (Option α)) = edgeBits (f : Sym2 (Option α)) at hbits
  apply Subtype.ext
  apply Sym2.ext
  intro x
  cases x with
  | none =>
      rw [none_mem_auxEdge_iff_card_edgeBits_eq_one e,
          none_mem_auxEdge_iff_card_edgeBits_eq_one f, hbits]
  | some i =>
      rw [some_mem_edge_iff_mem_edgeBits, some_mem_edge_iff_mem_edgeBits, hbits]

/-- The decoding map from auxiliary edges to earlier-link vertices is injective. -/
theorem decodeAuxEdge_injective {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    Function.Injective (decodeAuxEdge hdown hS) := by
  intro e f hef
  apply edgeBits_injective_aux
  apply symmDiff_right_injective S
  have hval := congrArg (fun T : EarlierLinkVertex D S => (T : Finset α)) hef
  simpa only [decodeAuxEdge_val, decode] using hval

/-- The vertices of the earlier scale-two link are canonically equivalent to the
edges of the auxiliary graph. -/
noncomputable def auxEdgeEquivEarlierLink {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    (auxGraph D S).edgeSet ≃ EarlierLinkVertex D S :=
  Equiv.ofBijective (decodeAuxEdge hdown hS)
    ⟨decodeAuxEdge_injective hdown hS, decodeAuxEdge_surjective hdown hS⟩



/-- Cardinality bookkeeping for symmetric difference. -/
theorem card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hB
    omega
  · apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1

/-- For nonempty sets of size at most two, distance at most two means either both
sets are singletons, or they share a coordinate. -/
theorem small_symmDiff_card_le_two_iff {α : Type*} [DecidableEq α]
    {A B : Finset α}
    (hA : A.card = 1 ∨ A.card = 2)
    (hB : B.card = 1 ∨ B.card = 2) :
    (A ∆ B).card ≤ 2 ↔
      (A.card = 1 ∧ B.card = 1) ∨ (A ∩ B).Nonempty := by
  have hcard := card_symmDiff_add_two_mul_card_inter A B
  constructor
  · intro hdist
    rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
    · exact Or.inl ⟨hA1, hB1⟩
    · right
      rw [← Finset.card_pos]
      omega
    · right
      rw [← Finset.card_pos]
      omega
    · right
      rw [← Finset.card_pos]
      omega
  · intro h
    rcases h with hsing | hinter
    · rcases hsing with ⟨hA1, hB1⟩
      omega
    · have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr hinter
      rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2 <;> omega

/-- The endpoints of the edge `ε(A)` associated with a flip. A singleton has
the extra endpoint `none`, and a two-element flip has only its coordinates. -/
def flipEndpoints {α : Type*} [DecidableEq α] (A : Finset α) : Finset (Option α) :=
  if A.card = 1 then insert none (A.image some) else A.image some

@[simp] theorem none_mem_flipEndpoints {α : Type*} [DecidableEq α] (A : Finset α) :
    none ∈ flipEndpoints A ↔ A.card = 1 := by
  by_cases h : A.card = 1 <;> simp [flipEndpoints, h]

@[simp] theorem some_mem_flipEndpoints {α : Type*} [DecidableEq α] (A : Finset α) (i : α) :
    some i ∈ flipEndpoints A ↔ i ∈ A := by
  by_cases h : A.card = 1 <;> simp [flipEndpoints, h]

private theorem flipEndpoints_inter_nonempty_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (flipEndpoints A ∩ flipEndpoints B).Nonempty ↔
      (A.card = 1 ∧ B.card = 1) ∨ (A ∩ B).Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hv
    cases v with
    | none => exact Or.inl ⟨(none_mem_flipEndpoints A).mp hA, (none_mem_flipEndpoints B).mp hB⟩
    | some i => exact Or.inr ⟨i, Finset.mem_inter.mpr
        ⟨(some_mem_flipEndpoints A i).mp hA, (some_mem_flipEndpoints B i).mp hB⟩⟩
  · rintro (⟨hA, hB⟩ | ⟨i, hi⟩)
    · exact ⟨none, Finset.mem_inter.mpr
        ⟨(none_mem_flipEndpoints A).mpr hA, (none_mem_flipEndpoints B).mpr hB⟩⟩
    · obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hi
      exact ⟨some i, Finset.mem_inter.mpr
        ⟨(some_mem_flipEndpoints A i).mpr hA, (some_mem_flipEndpoints B i).mpr hB⟩⟩

/-- Two one- or two-coordinate flips have symmetric difference at most two
exactly when their endpoint sets meet. -/
theorem small_symmDiff_card_le_two_iff_flipEndpoints {α : Type*} [DecidableEq α]
    {A B : Finset α} (hA : A.card = 1 ∨ A.card = 2) (hB : B.card = 1 ∨ B.card = 2) :
    (A ∆ B).card ≤ 2 ↔ (flipEndpoints A ∩ flipEndpoints B).Nonempty :=
  (small_symmDiff_card_le_two_iff hA hB).trans (flipEndpoints_inter_nonempty_iff A B).symm

/-- The flip endpoints recover the endpoints of every actual auxiliary edge. -/
theorem mem_flipEndpoints_edgeBits_iff {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α} (e : (auxGraph D S).edgeSet) (v : Option α) :
    v ∈ flipEndpoints (edgeBits (e : Sym2 (Option α))) ↔ v ∈ (e : Sym2 (Option α)) := by
  cases v with
  | none => rw [none_mem_flipEndpoints, none_mem_auxEdge_iff_card_edgeBits_eq_one e]
  | some i => rw [some_mem_flipEndpoints, some_mem_edge_iff_mem_edgeBits]

/-- Two auxiliary edges share an endpoint exactly when their coordinate labels
are either both singletons (the shared endpoint is `none`) or intersect. -/
theorem auxEdges_common_endpoint_iff {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e f : (auxGraph D S).edgeSet) :
    (∃ v, v ∈ (e : Sym2 (Option α)) ∧ v ∈ (f : Sym2 (Option α))) ↔
      ((edgeBits (e : Sym2 (Option α))).card = 1 ∧
       (edgeBits (f : Sym2 (Option α))).card = 1) ∨
      (edgeBits (e : Sym2 (Option α)) ∩
       edgeBits (f : Sym2 (Option α))).Nonempty := by
  simpa only [Finset.Nonempty, Finset.mem_inter, mem_flipEndpoints_edgeBits_iff] using
    flipEndpoints_inter_nonempty_iff (edgeBits (e : Sym2 (Option α))) (edgeBits (f : Sym2 (Option α)))

/-- The decisive metric/combinatorial identity: two distinct auxiliary edges are
adjacent in the line graph exactly when their decoded coordinate labels are at
Hamming distance at most two. -/
theorem lineGraph_adj_iff_edgeBits_dist_le_two {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (e f : (auxGraph D S).edgeSet) :
    (auxGraph D S).lineGraph.Adj e f ↔
      e ≠ f ∧
        (edgeBits (e : Sym2 (Option α)) ∆
         edgeBits (f : Sym2 (Option α))).card ≤ 2 := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  have hA := edgeBits_card_one_or_two e
  have hB := edgeBits_card_one_or_two f
  have hmetric := small_symmDiff_card_le_two_iff hA hB
  constructor
  · rintro ⟨hne, hcommon⟩
    refine ⟨hne, hmetric.mpr ?_⟩
    exact (auxEdges_common_endpoint_iff e f).mp hcommon
  · rintro ⟨hne, hdist⟩
    refine ⟨hne, ?_⟩
    exact (auxEdges_common_endpoint_iff e f).mpr (hmetric.mp hdist)

/-- The graph on earlier-link vertices induced by the scale-two Hamming metric. -/
def earlierLinkGraph {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    SimpleGraph (EarlierLinkVertex D S) where
  Adj T U := T ≠ U ∧ (((T : Finset α) ∆ (U : Finset α)).card ≤ 2)
  symm := ⟨by
    intro T U h
    refine ⟨h.1.symm, ?_⟩
    simpa [symmDiff_comm] using h.2
  ⟩
  loopless := ⟨by
    intro T h
    exact h.1 rfl
  ⟩

/-- Under the edge/link equivalence, line-graph adjacency is exactly scale-two
adjacency in the earlier link. -/
theorem decodeAuxEdge_adj_iff {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D)
    (e f : (auxGraph D S).edgeSet) :
    (earlierLinkGraph D S).Adj (decodeAuxEdge hdown hS e) (decodeAuxEdge hdown hS f) ↔
      (auxGraph D S).lineGraph.Adj e f := by
  change
    (decodeAuxEdge hdown hS e ≠ decodeAuxEdge hdown hS f ∧
      ((decodeAuxEdge hdown hS e : Finset α) ∆
       (decodeAuxEdge hdown hS f : Finset α)).card ≤ 2) ↔ _
  rw [lineGraph_adj_iff_edgeBits_dist_le_two]
  rw [decodeAuxEdge_symmDiff]
  constructor
  · rintro ⟨hne, hdist⟩
    exact ⟨fun hef => hne (congrArg (decodeAuxEdge hdown hS) hef), hdist⟩
  · rintro ⟨hne, hdist⟩
    exact ⟨fun hdec => hne (decodeAuxEdge_injective hdown hS hdec), hdist⟩

/-- The earlier scale-two link graph is isomorphic to the line graph of the
auxiliary split graph.  This is the graph-level form of the key local-link lemma. -/
noncomputable def lineGraphIsoEarlierLink {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    (auxGraph D S).lineGraph ≃g earlierLinkGraph D S where
  toEquiv := auxEdgeEquivEarlierLink hdown hS
  map_rel_iff' := by
    intro e f
    exact decodeAuxEdge_adj_iff hdown hS e f


end DaisyRips
