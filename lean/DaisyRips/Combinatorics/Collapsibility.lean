/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic

namespace DaisyRips

variable {V : Type*} [DecidableEq V]

/-- A sequence of elementary collapses to the void face family. The face
family here includes the empty simplex, which can itself be a free face. -/
inductive FaceCollapsible (d : ℕ) : Set (Finset V) → Prop
  | empty : FaceCollapsible d ∅
  | step {K : Set (Finset V)} {F U : Finset V}
      (hF : F ∈ K) (hU : U ∈ K) (hFU : F ⊆ U) (hcard : F.card ≤ d)
      (hfree : ∀ T ∈ K, F ⊆ T → T ⊆ U)
      (rest : FaceCollapsible d {T ∈ K | ¬ F ⊆ T}) : FaceCollapsible d K

private theorem FaceCollapsible.cone_over {K L : Set (Finset V)} {d : ℕ} (v : V)
    (hK : ∀ T ∈ K, v ∉ T) (hL : ∀ T ∈ L, v ∉ T)
    (hk : FaceCollapsible (d + 1) K) (hl : FaceCollapsible d L) :
    FaceCollapsible (d + 1) (K ∪ insert v '' L) := by
  induction hl with
  | empty => simpa using hk
  | @step L F U hF hU hFU hcard hfree rest ih =>
    have hInsert {A B : Finset V} (ha : v ∉ A) (h : insert v A ⊆ insert v B) : A ⊆ B :=
      fun x hx => (Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hx))).resolve_left
        (fun he => ha (he ▸ hx))
    refine .step (F := insert v F) (U := insert v U)
      (Or.inr ⟨F, hF, rfl⟩) (Or.inr ⟨U, hU, rfl⟩) (Finset.insert_subset_insert _ hFU)
      (by rw [Finset.card_insert_of_notMem (hL F hF)]; omega) ?_ ?_
    · intro T hT h
      rcases hT with hT | ⟨S, hS, rfl⟩
      · exact (hK T hT (h (Finset.mem_insert_self _ _))).elim
      · exact Finset.insert_subset_insert _ (hfree S hS (hInsert (hL F hF) h))
    · have he : {T ∈ K ∪ insert v '' L | ¬ insert v F ⊆ T} =
          K ∪ insert v '' {S ∈ L | ¬ F ⊆ S} := by
        ext T
        constructor
        · rintro ⟨hT | ⟨S, hS, rfl⟩, h⟩
          · exact Or.inl hT
          · exact Or.inr ⟨S, ⟨hS, fun hs => h (Finset.insert_subset_insert _ hs)⟩, rfl⟩
        · rintro (hT | ⟨S, ⟨hS, hn⟩, rfl⟩)
          · exact ⟨Or.inl hT, fun h => hK T hT (h (Finset.mem_insert_self _ _))⟩
          · exact ⟨Or.inr ⟨S, hS, rfl⟩, fun h => hn (hInsert (hL F hF) h)⟩
      rw [he]
      exact ih fun S hS => hL S hS.1

/-- The subface closure of a set of generators. -/
def generatedFaceFamily (G : Set (Finset V)) : Set (Finset V) :=
  {S | ∃ U ∈ G, S ⊆ U}

/-- Lew's ordered-witness bound on collapsibility. It suffices to bound the
sequences relative to any generating family, in particular the maximal faces. -/
theorem generatedFaceFamily_collapsible_of_ordered_witness_bound
    (P : Finset V) (G : Set (Finset V)) (hP : ∀ U ∈ G, U ⊆ P) (d : ℕ)
    (hBound : ∀ (k : ℕ) (v : Fin k → V) (U : Fin (k + 1) → Finset V),
      (∀ j, U j ∈ G) →
      (∀ i, v i ∉ U i.castSucc) →
      (∀ i j, i.castSucc < j → v i ∈ U j) → k ≤ d) :
    FaceCollapsible d (generatedFaceFamily G) := by
  classical
  induction P using Finset.strongInduction generalizing G d with
  | H P ih =>
    by_cases hSplit : ∃ U ∈ G, ∃ W ∈ G, ¬ U ⊆ W
    · obtain ⟨U, hU, W, hW, hUW⟩ := hSplit
      obtain ⟨x, hxU, hxW⟩ := Finset.not_subset.mp hUW
      have hxP := hP U hU hxU
      have hlt : P.erase x ⊂ P := Finset.erase_ssubset hxP
      let D := (fun T : Finset V => T.erase x) '' G
      let L := (fun T : Finset V => T.erase x) '' {T ∈ G | x ∈ T}
      have hErase (T : Finset V) (hT : T ∈ G) : T.erase x ⊆ P.erase x :=
        Finset.erase_subset_erase _ (hP T hT)
      have hd : FaceCollapsible d (generatedFaceFamily D) := by
        refine ih _ hlt D (by rintro _ ⟨T, hT, rfl⟩; exact hErase T hT) d ?_
        intro k v σ hσ hmiss hprev
        choose τ hτ he using hσ
        have hn (i : Fin k) : v i ≠ x := by
          have hm := hprev i (Fin.last k) (Fin.castSucc_lt_last i)
          rw [← he] at hm
          exact (Finset.mem_erase.mp hm).1
        exact hBound k v τ hτ (fun i hm => hmiss i ((he _).symm ▸ Finset.mem_erase.mpr ⟨hn i, hm⟩))
          (fun i j hij => Finset.mem_of_mem_erase ((he j).symm ▸ hprev i j hij))
      have hSplitFamilies : generatedFaceFamily G =
          generatedFaceFamily D ∪ insert x '' generatedFaceFamily L := by
        ext T
        constructor
        · rintro ⟨S, hS, hTS⟩
          by_cases hxT : x ∈ T
          · exact Or.inr ⟨T.erase x, ⟨S.erase x, ⟨S, ⟨hS, hTS hxT⟩, rfl⟩,
                Finset.erase_subset_erase _ hTS⟩, Finset.insert_erase hxT⟩
          · exact Or.inl ⟨S.erase x, ⟨S, hS, rfl⟩,
              fun y hy => Finset.mem_erase.mpr ⟨fun he => hxT (he ▸ hy), hTS hy⟩⟩
        · rintro (⟨_, ⟨S, hS, rfl⟩, hTS⟩ | ⟨F, ⟨_, ⟨S, ⟨hS, hxS⟩, rfl⟩, hFS⟩, rfl⟩)
          · exact ⟨S, hS, hTS.trans (Finset.erase_subset _ _)⟩
          · exact ⟨S, hS, Finset.insert_subset hxS (hFS.trans (Finset.erase_subset _ _))⟩
      have hLinkBound (k : ℕ) (v : Fin k → V) (σ : Fin (k + 1) → Finset V)
          (hσ : ∀ j, σ j ∈ L) (hmiss : ∀ i, v i ∉ σ i.castSucc)
          (hprev : ∀ i j, i.castSucc < j → v i ∈ σ j) : k + 1 ≤ d := by
        choose τ hτ he using hσ
        have hn (i : Fin k) : v i ≠ x := by
          have hm := hprev i (Fin.last k) (Fin.castSucc_lt_last i)
          rw [← he] at hm
          exact (Finset.mem_erase.mp hm).1
        apply hBound (k + 1) (Fin.cons x v) (Fin.cons W τ)
        · exact Fin.cases hW (fun j => (hτ j).1)
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hxW
          · simpa only [Fin.cons_succ, Fin.castSucc_succ] using
              fun hm => hmiss j ((he _).symm ▸ Finset.mem_erase.mpr ⟨hn j, hm⟩)
        · intro i j
          refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
          · simp
          · intro _
            simpa using (hτ b).2
          · simp
          · intro h
            have hab : a.castSucc < b := (Fin.succ_lt_succ_iff.mp h)
            simpa only [Fin.cons_succ] using Finset.mem_of_mem_erase ((he b).symm ▸ hprev a b hab)
      have hpos : 1 ≤ d := by
        apply hLinkBound 0 Fin.elim0 (fun _ => U.erase x) (fun _ => ⟨U, ⟨hU, hxU⟩, rfl⟩)
        · intro i
          exact i.elim0
        · intro i
          exact i.elim0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpos
      rw [Nat.add_comm] at hd ⊢
      have hl : FaceCollapsible m (generatedFaceFamily L) := by
        refine ih _ hlt L (by rintro _ ⟨T, hT, rfl⟩; exact hErase T hT.1) m ?_
        intro k v σ hσ hmiss hprev
        have := hLinkBound k v σ hσ hmiss hprev
        omega
      rw [hSplitFamilies]
      exact FaceCollapsible.cone_over x
        (by rintro T ⟨_, ⟨S, _, rfl⟩, hT⟩ hx; exact Finset.notMem_erase x S (hT hx))
        (by rintro T ⟨_, ⟨S, _, rfl⟩, hT⟩ hx; exact Finset.notMem_erase x S (hT hx)) hd hl
    · push Not at hSplit
      by_cases hG : G.Nonempty
      · obtain ⟨U, hU⟩ := hG
        have hK : generatedFaceFamily G = {T | T ⊆ U} := by
          ext T
          exact ⟨fun ⟨W, hW, hTW⟩ => hTW.trans (hSplit W hW U hU), fun h => ⟨U, hU, h⟩⟩
        rw [hK]
        exact .step (F := ∅) (U := U) (Finset.empty_subset _) Finset.Subset.rfl
          (Finset.empty_subset _) (by simp) (fun _ h _ => h)
          (by simpa using (FaceCollapsible.empty (V := V) (d := d)))
      · rw [Set.not_nonempty_iff_eq_empty.mp hG]
        have he : generatedFaceFamily (∅ : Set (Finset V)) = ∅ := by ext; simp [generatedFaceFamily]
        rw [he]
        exact .empty

/-- A sequence of elementary simplicial collapses. In each step the free face
has exactly one more vertex in its unique maximal coface. -/
inductive SimplicialCollapse : Set (Finset V) → Set (Finset V) → Prop
  | refl (K) : SimplicialCollapse K K
  | step {K L : Set (Finset V)} {F : Finset V} {v : V}
      (hv : v ∉ F) (hF : F ∈ K) (hU : insert v F ∈ K) (hne : F.Nonempty)
      (hfree : ∀ T ∈ K, F ⊆ T → T ⊆ insert v F)
      (rest : SimplicialCollapse {T ∈ K | ¬ F ⊆ T} L) : SimplicialCollapse K L

private theorem SimplicialCollapse.trans {K L M : Set (Finset V)}
    (h : SimplicialCollapse K L) (g : SimplicialCollapse L M) :
    SimplicialCollapse K M := by
  induction h with
  | refl => exact g
  | step hv hF hU hne hfree _ ih => exact .step hv hF hU hne hfree (ih g)

private theorem subset_insert_erase_of_subset {F T : Finset V} {v : V} (hv : v ∉ F)
    (h : F ⊆ T) : F ⊆ T.erase v :=
  fun _ hx => Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hx), h hx⟩

private theorem remove_high_interval {K J : Set (Finset V)} {F U : Finset V}
    {d : ℕ} (hd : 0 < d) {v : V} (hvF : v ∉ F) (hvU : v ∈ U)
    (hU : U ∈ K) (hSub : ∀ ⦃S T⦄, S ⊆ T → T ∈ K → S ∈ K)
    (hKJ : K ⊆ J) (hJ : ∀ T ∈ J, d < T.card → T ∈ K)
    (hfree : ∀ T ∈ K, F ⊆ T → T ⊆ U) :
    ∃ L, SimplicialCollapse J L ∧ {T ∈ K | ¬ F ⊆ T} ⊆ L ∧
      ∀ T ∈ L, d < T.card → T ∈ K ∧ ¬ F ⊆ T := by
  classical
  let pairs := U.powerset.filter fun A => F ⊆ A ∧ v ∉ A ∧ d ≤ A.card
  let family (P : Finset (Finset V)) := {T ∈ J | T.erase v ∈ pairs → T.erase v ∈ P}
  have hFamily : family pairs = J := by ext; simp [family]
  have hProcess (P : Finset (Finset V)) (hP : P ⊆ pairs) :
      SimplicialCollapse (family P) (family ∅) := by
    induction P using Finset.strongInduction with
    | H P ih =>
      by_cases hNe : P.Nonempty
      · obtain ⟨A, hA, hMax⟩ := Finset.exists_max_image P Finset.card hNe
        obtain ⟨hAU, hFA, hva, hCard⟩ := Finset.mem_filter.mp (hP hA)
        let B := insert v A
        have hBU : B ⊆ U := Finset.insert_subset hvU (Finset.mem_powerset.mp hAU)
        have hEraseA : A.erase v = A := Finset.erase_eq_of_notMem hva
        have hEraseB : B.erase v = A := Finset.erase_insert hva
        have hAF : A ∈ family P := ⟨hKJ (hSub (Finset.mem_powerset.mp hAU) hU),
          fun _ => hEraseA.symm ▸ hA⟩
        have hBF : B ∈ family P := ⟨hKJ (hSub hBU hU), fun _ => hEraseB.symm ▸ hA⟩
        have hMaximal (T : Finset V) (hT : T ∈ family P) (hAT : A ⊆ T) : T ⊆ B := by
          by_cases hBig : d < T.card
          · have hTU := hfree T (hJ T hT.1 hBig) (hFA.trans hAT)
            have hAerase := subset_insert_erase_of_subset hva hAT
            have hPair : T.erase v ∈ pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTU),
                hFA.trans hAerase, Finset.notMem_erase _ _, hCard.trans (Finset.card_le_card hAerase)⟩
            have hEq := Finset.eq_of_subset_of_card_le hAerase (hMax _ (hT.2 hPair))
            intro x hx
            by_cases h : x = v
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert_of_mem (hEq.symm ▸ Finset.mem_erase.mpr ⟨h, hx⟩)
          · have hEq := Finset.eq_of_subset_of_card_le hAT ((not_lt.mp hBig).trans hCard)
            exact hEq ▸ Finset.subset_insert _ _
        have hNext : {T ∈ family P | ¬ A ⊆ T} = family (P.erase A) := by
          ext T
          constructor
          · rintro ⟨hT, hAT⟩
            exact ⟨hT.1, fun hPair => Finset.mem_erase.mpr ⟨
              fun he => hAT (he.symm ▸ Finset.erase_subset _ _), hT.2 hPair⟩⟩
          · intro hT
            have hOld : T ∈ family P :=
              ⟨hT.1, fun hPair => Finset.mem_of_mem_erase (hT.2 hPair)⟩
            refine ⟨hOld, fun hAT => ?_⟩
            have hEq : T.erase v = A := by
              refine Finset.Subset.antisymm ?_ (subset_insert_erase_of_subset hva hAT)
              intro x hx
              have hxB := hMaximal T hOld hAT (Finset.mem_of_mem_erase hx)
              exact (Finset.mem_insert.mp hxB).resolve_left (Finset.mem_erase.mp hx).1
            exact (Finset.mem_erase.mp (hT.2 (hEq.symm ▸ hP hA))).1 hEq
        refine .step hva hAF hBF (Finset.card_pos.mp (hd.trans_le hCard)) hMaximal ?_
        rw [hNext]
        exact ih _ (Finset.erase_ssubset hA) ((Finset.erase_subset _ _).trans hP)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNe]
        exact .refl _
  refine ⟨family ∅, hFamily ▸ hProcess pairs Finset.Subset.rfl, ?_, ?_⟩
  · intro T hT
    exact ⟨hKJ hT.1, fun hPair => (hT.2 ((Finset.mem_filter.mp hPair).2.1.trans
      (Finset.erase_subset _ _))).elim⟩
  · intro T hT hBig
    have hTK := hJ T hT.1 hBig
    refine ⟨hTK, fun hFT => ?_⟩
    have hCard : d ≤ (T.erase v).card := by
      by_cases hvT : v ∈ T
      · rw [Finset.card_erase_of_mem hvT]
        omega
      · rw [Finset.erase_eq_of_notMem hvT]
        exact hBig.le
    exact Finset.notMem_empty _ (hT.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (hfree T hTK hFT)),
        subset_insert_erase_of_subset hvF hFT, Finset.notMem_erase _ _, hCard⟩))

/-- Wegner's reduction to a low-dimensional subcomplex by simplicial
collapses. If the free face is itself a facet, its size is already within
the dimension bound and it can be retained in the final subcomplex. -/
theorem FaceCollapsible.exists_simplicialCollapse_card_le {K : Set (Finset V)} {d : ℕ}
    (h : FaceCollapsible d K) (hd : 0 < d)
    (hK : ∀ ⦃S T⦄, S ⊆ T → T ∈ K → S ∈ K) :
    ∃ L, SimplicialCollapse K L ∧ ∀ T ∈ L, T.card ≤ d := by
  have aux {K : Set (Finset V)} (h : FaceCollapsible d K) (J : Set (Finset V))
      (hK : ∀ ⦃S T⦄, S ⊆ T → T ∈ K → S ∈ K)
      (hKJ : K ⊆ J) (hJ : ∀ T ∈ J, d < T.card → T ∈ K) :
      ∃ L, SimplicialCollapse J L ∧ ∀ T ∈ L, T.card ≤ d := by
    induction h generalizing J with
    | empty =>
      exact ⟨J, .refl J, fun T hT => le_of_not_gt (fun hl => hJ T hT hl)⟩
    | @step K F U hF hU hFU hCard hFree _ ih =>
      have hLower {A B : Finset V} (hAB : A ⊆ B) (hB : B ∈ {T ∈ K | ¬ F ⊆ T}) :
          A ∈ {T ∈ K | ¬ F ⊆ T} :=
        ⟨hK hAB hB.1, fun hFA => hB.2 (hFA.trans hAB)⟩
      by_cases hBig : d < U.card
      · obtain ⟨v, hvU, hvF⟩ := Finset.not_subset.mp
          (show ¬ U ⊆ F from fun h => (not_le_of_gt hBig) ((Finset.card_le_card h).trans hCard))
        obtain ⟨L, hJL, hKL, hHigh⟩ :=
          remove_high_interval hd hvF hvU hU hK hKJ hJ hFree
        obtain ⟨R, hLR, hDim⟩ := ih L (fun _ _ => hLower) hKL hHigh
        exact ⟨R, hJL.trans hLR, hDim⟩
      · refine ih J (fun _ _ => hLower) (fun T hT => hKJ hT.1) ?_
        intro T hT hSize
        have hTK := hJ T hT hSize
        exact ⟨hTK, fun hFT => not_lt_of_ge
          ((Finset.card_le_card (hFree T hTK hFT)).trans (not_lt.mp hBig)) hSize⟩
  exact aux h K hK (fun _ hx => hx) (fun _ hx _ => hx)


end DaisyRips
