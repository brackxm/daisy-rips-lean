/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Collapsibility
import DaisyRips.Combinatorics.ScaleThreeCube
import DaisyRips.Homology.AbstractComplexRelativeComparison
import DaisyRips.Topology.SimplicialCollapse
import Mathlib.LinearAlgebra.FreeModule.PID

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open Convexity ContinuousMap SimpleGraph
open scoped Classical Simplicial symmDiff

namespace DaisyRips

noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {D : Set (Finset α)}
variable (r : ℕ)

/-- The graph joining distinct Boolean vertices at Hamming distance at most r. -/
def hammingRipsGraph (D : Set (Finset α)) : SimpleGraph D where
  Adj A B := A ≠ B ∧ (A.1 ∆ B.1).card ≤ r
  symm.symm A B h := ⟨h.1.symm, by simpa only [symmDiff_comm] using h.2⟩
  loopless.irrefl A h := h.1 rfl

/-- The Vietoris–Rips complex of a Boolean family at scale r. -/
def hammingRipsComplex (D : Set (Finset α)) : AbstractSimplicialComplex D :=
  cliqueComplex (hammingRipsGraph r D)

/-- The clique complex on a subset of a radius-r Hamming ball is
(2^r - 1)-collapsible when the center has a far witness. -/
theorem hammingRips_ball_collapsible (D : Set (Finset α)) {y z : Finset α}
    (hyz : r < (y ∆ z).card) (hD : ∀ x ∈ D, (y ∆ x).card ≤ r) :
    FaceCollapsible (2 ^ r - 1)
      ({F | F = ∅ ∨ F ∈ hammingRipsComplex r D} : Set (Finset D)) := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let K : Set (Finset D) := {F | F = ∅ ∨ F ∈ hammingRipsComplex r D}
  let G : Set (Finset D) := {F | F ∈ K ∧ ∀ T ∈ K, F ⊆ T → T ⊆ F}
  have hClique (F : Finset D) : F ∈ K ↔
      ∀ a ∈ F, ∀ b ∈ F, (a.val ∆ b.val).card ≤ r := by
    constructor
    · rintro (rfl | hF) a ha b hb
      · simp at ha
      · by_cases h : a = b
        · simp [h]
        · exact (hF.2 ha hb h).2
    · intro h
      by_cases hF : F = ∅
      · exact Or.inl hF
      · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hF, fun a ha b hb hn =>
          ⟨hn, h a ha b hb⟩⟩
  have hGenerated : generatedFaceFamily G = K := by
    ext F
    constructor
    · rintro ⟨U, hU, hFU⟩
      exact (hClique F).mpr fun a ha b hb => (hClique U).mp hU.1 a (hFU ha) b (hFU hb)
    · intro hF
      let S : Finset (Finset D) := Finset.univ.filter fun T => T ∈ K ∧ F ⊆ T
      obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image S Finset.card
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, Finset.Subset.rfl⟩⟩
      obtain ⟨hUK, hFU⟩ := (Finset.mem_filter.mp hU).2
      refine ⟨U, ⟨hUK, ?_⟩, hFU⟩
      intro T hTK hUT
      exact (Finset.eq_of_subset_of_card_le hUT
        (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTK, hFU.trans hUT⟩))).ge
  change FaceCollapsible (2 ^ r - 1) K
  rw [← hGenerated]
  apply generatedFaceFamily_collapsible_of_ordered_witness_bound Finset.univ G
    (fun U _ => Finset.subset_univ U)
  intro k v σ hσ hmiss hprev
  have hfar (i : Fin k) : ∃ w ∈ σ i.castSucc, r < ((v i).val ∆ w.val).card := by
    by_contra! h
    let T := σ i.castSucc
    have hInsert : insert (v i) T ∈ K := (hClique _).mpr (by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · simp
        · exact h b hb
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [symmDiff_comm]
          exact h a ha
        · exact (hClique T).mp (hσ i.castSucc).1 a ha b hb)
    exact hmiss i ((hσ i.castSucc).2 _ hInsert (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  choose w hw hfar using hfar
  apply closeSkewPairs_ball_le_of_skew_bound hammingSkewPairs_le
    (fun i => (v i).val) (fun i => (w i).val) _ _ hyz
    (fun i => hD _ (v i).prop) (fun i => hD _ (w i).prop)
  · exact ⟨hfar, fun i j hij =>
      (hClique _).mp (hσ j.castSucc).1 _ (hprev i j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
        _ (hw j)⟩
  · intro i j
    exact (hClique _).mp (hσ (Fin.last k)).1 _ (hprev i _ (Fin.castSucc_lt_last i))
      _ (hprev j _ (Fin.castSucc_lt_last j))

/-- The radius-r Hamming-ball model has homotopy dimension at most
2^r - 2 for positive r and a far witness. -/
theorem hammingRips_ball_homotopy_dimension (D : Set (Finset α)) (hr : 0 < r)
    {y z : Finset α} (hyz : r < (y ∆ z).card) (hD : ∀ x ∈ D, (y ∆ x).card ≤ r) :
    ∃ L : PreAbstractSimplicialComplex D, (∀ F ∈ L.faces, F.card ≤ 2 ^ r - 1) ∧
      Nonempty (geometricRealization (hammingRipsComplex r D) ≃ₕ
        {x : StdSimplex ℝ D // x.weights.support ∈ L.faces}) := by
  let : Fintype D := Fintype.ofFinite D
  have hp : 1 < (2 : ℕ) ^ r := one_lt_pow₀ (by decide) hr.ne'
  exact geometricRealization_homotopy_dimension_of_collapsible (hammingRipsComplex r D)
    (by omega) (hammingRips_ball_collapsible r D hyz hD)

private theorem hammingRipsInclusion_faces {E : Set (Finset α)} (h : E ⊆ D) :
    ∀ F ∈ hammingRipsComplex r E, F.image (scaleThreeVertexInclusion h) ∈ hammingRipsComplex r D := by
  intro F hF
  let j := scaleThreeVertexInclusion h
  refine ⟨hF.1.image _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨hxy, (hF.2 ha hb (fun he => hxy (congrArg j he))).2⟩

/-- The realization map induced by inclusion of Hamming vertex subsets. -/
def hammingRipsInclusion {E : Set (Finset α)} (h : E ⊆ D) :
    TopCat.of (geometricRealization (hammingRipsComplex r E)) ⟶
      TopCat.of (geometricRealization (hammingRipsComplex r D)) :=
  TopCat.ofHom (realizationMap (scaleThreeVertexInclusion h) (hammingRipsInclusion_faces r h))

private abbrev integralHomologyFunctor (n : ℕ) : TopCat ⥤ ModuleCat ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

private def hammingCliqueFamily (R : Finset (Finset α)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (x ∆ y).card ≤ r

private def hammingResidualLink (R : Finset (Finset α)) (x : Finset α) : Finset (Finset α) :=
  R.filter fun y => y ≠ x ∧ (x ∆ y).card ≤ r

private abbrev snocFinsets {s : ℕ} (a : Fin s → Finset α) (x : Finset α) :
    Fin (s + 1) → Finset α :=
  Fin.snoc (α := fun _ => Finset α) a x

private theorem hamming_extendCloseSkew {P R : Finset (Finset α)} {s : ℕ}
    (a b : Fin s → Finset α) (hR : R ⊆ P)
    (ha : ∀ i, a i ∈ P) (hskew : HammingSkewPairs r a b)
    (hclose : ∀ i j, (a i ∆ a j).card ≤ r)
    (hn : ¬ hammingCliqueFamily r R) :
    ∃ x ∈ R, ∃ y ∈ P, HammingSkewPairs r (snocFinsets a x) (snocFinsets b y) := by
  let A := (Finset.univ : Finset (Fin s)).image a
  let C := (P.powerset).filter fun T => A ⊆ T ∧ hammingCliqueFamily r T
  have hA : A ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.Subset.rfl, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha i
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact hclose i j
  obtain ⟨T, hT, hMax⟩ := Finset.exists_max_image C Finset.card ⟨A, hA⟩
  have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  obtain ⟨hAT, hTc⟩ := (Finset.mem_filter.mp hT).2
  have hRT : ¬ R ⊆ T := fun hsub => hn (fun x hx y hy => hTc x (hsub hx) y (hsub hy))
  obtain ⟨x, hx, hxT⟩ := Finset.not_subset.mp hRT
  have hw : ∃ y ∈ T, r < (x ∆ y).card := by
    by_contra! h
    have hInsert : insert x T ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hR hx) hTP),
        hAT.trans (Finset.subset_insert _ _), ?_⟩
      intro z hz w hw
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · rcases Finset.mem_insert.mp hw with rfl | hwT
        · simp
        · exact h w hwT
      · rcases Finset.mem_insert.mp hw with rfl | hwT
        · rw [symmDiff_comm]
          exact h z hzT
        · exact hTc z hzT w hwT
    have hcard := hMax _ hInsert
    rw [Finset.card_insert_of_notMem hxT] at hcard
    omega
  obtain ⟨y, hy, hxdy⟩ := hw
  refine ⟨x, hx, y, hTP hy, ?_⟩
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [snocFinsets, Fin.snoc_last] using hxdy
    · simpa only [snocFinsets, Fin.snoc_castSucc] using hskew.1 j
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun h => ((not_lt_of_ge (Fin.le_last _)) h).elim
    · refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) j
      · simpa only [snocFinsets, Fin.snoc_castSucc, Fin.snoc_last] using
          hTc (a i) (hAT (Finset.mem_image_of_mem _ (Finset.mem_univ _))) y hy
      · have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp h
        simpa only [snocFinsets, Fin.snoc_castSucc] using hskew.2 i j hij

private theorem hamming_snocClose {R : Finset (Finset α)} {s : ℕ}
    (a : Fin s → Finset α) (hclose : ∀ i j, (a i ∆ a j).card ≤ r)
    (hNear : ∀ x ∈ R, ∀ i, (a i ∆ x).card ≤ r) {x : Finset α} (hx : x ∈ R) :
    ∀ i j : Fin (s + 1), ((snocFinsets a x i : Finset α) ∆ (snocFinsets a x j : Finset α)).card ≤ r := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simpa only [snocFinsets, Fin.snoc_last, Fin.snoc_castSucc, symmDiff_comm] using hNear x hx j
  · simpa only [snocFinsets, Fin.snoc_last, Fin.snoc_castSucc] using hNear x hx i
  · simpa only [snocFinsets, Fin.snoc_castSucc] using hclose i j

omit [Fintype α] in
private theorem hamming_snocNear {R : Finset (Finset α)} {s : ℕ}
    (a : Fin s → Finset α) (hNear : ∀ x ∈ R, ∀ i, (a i ∆ x).card ≤ r) (x : Finset α) :
    ∀ z ∈ hammingResidualLink r R x, ∀ i : Fin (s + 1), ((snocFinsets a x i : Finset α) ∆ z).card ≤ r := by
  intro z hz i
  obtain ⟨hzR, _, hzx⟩ := Finset.mem_filter.mp hz
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [snocFinsets, Fin.snoc_last] using hzx
  · simpa only [snocFinsets, Fin.snoc_castSucc] using hNear z hzR j

private def hammingResidualDeletionIso (R : Finset (Finset α)) (x : (R : Set (Finset α))) :
    AbstractComplexIso (vertexDeletion (hammingRipsComplex r (↑R : Set (Finset α))) x)
      (hammingRipsComplex r (↑(R.erase x.val) : Set (Finset α))) := by
  let G := hammingRipsGraph r (↑R : Set (Finset α))
  have he : vertexDeletion (cliqueComplex G) x = cliqueComplex (G.induce {v | v ≠ x}) := by
    ext S
    change S.image Subtype.val ∈ cliqueComplex G ↔ S ∈ cliqueComplex (G.induce {v | v ≠ x})
    simp [mem_cliqueComplex_iff, Finset.coe_image, SimpleGraph.isClique_induce_iff]
  let e : {v : (↑R : Set (Finset α)) // v ≠ x} ≃ (↑(R.erase x.val) : Set (Finset α)) :=
    ⟨fun v => ⟨v.val.val, Finset.mem_erase.mpr ⟨fun h => v.prop (Subtype.ext h), v.val.prop⟩⟩,
      fun v => ⟨⟨v.val, (Finset.mem_erase.mp v.prop).2⟩,
        fun h => (Finset.mem_erase.mp v.prop).1 (congrArg Subtype.val h)⟩,
      fun _ => rfl, fun _ => rfl⟩
  let g : G.induce {v | v ≠ x} ≃g hammingRipsGraph r (↑(R.erase x.val) : Set (Finset α)) := by
    refine ⟨e, ?_⟩
    intro u v
    change (e u ≠ e v ∧ (u.val.val ∆ v.val.val).card ≤ r) ↔
      (u.val ≠ v.val ∧ (u.val.val ∆ v.val.val).card ≤ r)
    exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))
  refine ⟨e, fun T => ?_⟩
  change T.map e.toEmbedding ∈ cliqueComplex _ ↔ T ∈ vertexDeletion (cliqueComplex G) x
  rw [he]
  exact (cliqueComplexIsoOfGraphIso g).map_face_iff T

private def hammingResidualLinkIso (R : Finset (Finset α)) (x : (R : Set (Finset α))) :
    AbstractComplexIso (vertexLink (hammingRipsComplex r (↑R : Set (Finset α))) x)
      (hammingRipsComplex r (↑(hammingResidualLink r R x.val) : Set (Finset α))) := by
  let G := hammingRipsGraph r (↑R : Set (Finset α))
  rw [hammingRipsComplex, vertexLink_cliqueComplex_eq, hammingRipsComplex]
  let e : LinkVertex (cliqueComplex G) x ≃ (↑(hammingResidualLink r R x.val) : Set (Finset α)) :=
    { toFun := fun v => by
        have h := (mem_cliqueLinkVertex_iff_adj G x v.val).mp v.prop
        exact ⟨v.val.val, Finset.mem_filter.mpr ⟨v.val.prop,
          fun he => h.1 (Subtype.ext he.symm), h.2⟩⟩
      invFun := fun v => by
        obtain ⟨hv, hn, hd⟩ := Finset.mem_filter.mp v.prop
        let w : ↑(↑R : Set (Finset α)) := ⟨v.val, hv⟩
        exact ⟨w, (mem_cliqueLinkVertex_iff_adj G x w).mpr
          ⟨fun h => hn (congrArg Subtype.val h.symm), hd⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine cliqueComplexIsoOfGraphIso ⟨e, ?_⟩
  intro u v
  change (e u ≠ e v ∧ (u.val.val ∆ v.val.val).card ≤ r) ↔
    (u.val ≠ v.val ∧ (u.val.val ∆ v.val.val).card ≤ r)
  exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))

private theorem hammingCliqueFamily_contractible {R : Finset (Finset α)}
    (hR : R.Nonempty) (hclique : hammingCliqueFamily r R) :
    ContractibleSpace (geometricRealization (hammingRipsComplex r (↑R : Set (Finset α)))) := by
  obtain ⟨v, hv⟩ := hR
  exact cliqueRealization_contractible _
    (fun x _ y _ hne => ⟨hne, hclique x.val x.prop y.val y.prop⟩) ⟨v, hv⟩

private theorem hamming_emptyFamily_homology_isZero (n : ℕ) {R : Finset (Finset α)} (hR : R = ∅) :
    IsZero (integralSingularHomology n (geometricRealization (hammingRipsComplex r (↑R : Set (Finset α))))) := by
  subst R
  let : IsEmpty (geometricRealization (hammingRipsComplex r (↑(∅ : Finset (Finset α)) : Set (Finset α)))) :=
    ⟨fun x => by
      obtain ⟨v, _⟩ := x.val.support_weights_nonempty
      exact Finset.notMem_empty _ v.prop⟩
  exact integralSingularHomology_isZero_of_isEmpty _ n

private theorem hamming_homology_isZero_of_cliqueFamily {R : Finset (Finset α)} {n : ℕ} (hn : n ≠ 0)
    (hclique : hammingCliqueFamily r R) :
    IsZero (integralSingularHomology n (geometricRealization (hammingRipsComplex r (↑R : Set (Finset α))))) := by
  rcases R.eq_empty_or_nonempty with h | h
  · exact hamming_emptyFamily_homology_isZero r n h
  · let := hammingCliqueFamily_contractible r h hclique
    exact isZero_integralSingularHomology_of_contractible n _ hn

/-- The deletion branch retains the recorded sequence, while a link branch
appends a pair witnessed by an original maximal clique. A bound on the
recorded pairs therefore bounds the positive homological degrees. -/
private theorem hammingRips_homologyIsZero_of_closeSkew_aux
    (P : Finset (Finset α)) (c : ℕ)
    (hBound : ∀ {s : ℕ} (a b : Fin s → Finset α), (∀ i, a i ∈ P) → (∀ i, b i ∈ P) →
      HammingSkewPairs r a b → (∀ i j, (a i ∆ a j).card ≤ r) → s ≤ c)
    (R : Finset (Finset α)) (hRP : R ⊆ P) {s n : ℕ} (hn : n ≠ 0) (hnc : c ≤ s + n)
    (a b : Fin s → Finset α) (ha : ∀ i, a i ∈ P) (hb : ∀ i, b i ∈ P)
    (hskew : HammingSkewPairs r a b) (hclose : ∀ i j, (a i ∆ a j).card ≤ r)
    (hNear : ∀ x ∈ R, ∀ i, (a i ∆ x).card ≤ r) :
    IsZero (integralSingularHomology n (geometricRealization (hammingRipsComplex r (↑R : Set (Finset α))))) := by
  induction R using Finset.strongInductionOn generalizing s n with
  | _ R ih =>
    by_cases hclique : hammingCliqueFamily r R
    · exact hamming_homology_isZero_of_cliqueFamily r hn hclique
    obtain ⟨x, hx, y, hy, hskew'⟩ := hamming_extendCloseSkew r a b hRP ha hskew hclose hclique
    let a' : Fin (s + 1) → Finset α := snocFinsets a x
    let b' : Fin (s + 1) → Finset α := snocFinsets b y
    have ha' (i : Fin (s + 1)) : a' i ∈ P := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [a', snocFinsets, Fin.snoc_last] using hRP hx
      · simpa only [a', snocFinsets, Fin.snoc_castSucc] using ha j
    have hb' (i : Fin (s + 1)) : b' i ∈ P := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [b', snocFinsets, Fin.snoc_last] using hy
      · simpa only [b', snocFinsets, Fin.snoc_castSucc] using hb j
    have hclose' := hamming_snocClose r a hclose hNear hx
    have hNear' := hamming_snocNear r a hNear x
    let v : (R : Set (Finset α)) := ⟨x, hx⟩
    let K := hammingRipsComplex r (↑R : Set (Finset α))
    let S := hammingResidualLink r R x
    have hSR : S ⊆ R := Finset.filter_subset _ _
    have hSRlt : S ⊂ R := hSR.ssubset_of_ne (fun he => (Finset.mem_filter.mp (he.symm ▸ hx)).2.1 rfl)
    have hOld := ih (R.erase x) (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans hRP)
      hn hnc a b ha hb hskew hclose (fun z hz => hNear z (Finset.mem_of_mem_erase hz))
    have hDel := hOld.of_iso (integralSingularHomologyIso n
      (realizationHomotopyEquivOfIso (hammingResidualDeletionIso r R v)))
    let e := realizationHomotopyEquivOfIso (hammingResidualLinkIso r R v)
    apply vertexDeletion_integralHomology_isZero K v hn hDel
    by_cases hn1 : n = 1
    · have hS : hammingCliqueFamily r S := by
        by_contra hnS
        obtain ⟨u, hu, w, hw, hskew''⟩ := hamming_extendCloseSkew r a' b'
          (hSR.trans hRP) ha' hskew' hclose' hnS
        have hau : ∀ i : Fin (s + 2), (snocFinsets a' u i : Finset α) ∈ P := by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [snocFinsets, Fin.snoc_last] using hRP (hSR hu)
          · simpa only [snocFinsets, Fin.snoc_castSucc] using ha' j
        have hbw : ∀ i : Fin (s + 2), (snocFinsets b' w i : Finset α) ∈ P := by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [snocFinsets, Fin.snoc_last] using hw
          · simpa only [snocFinsets, Fin.snoc_castSucc] using hb' j
        have h := hBound _ _ hau hbw hskew'' (hamming_snocClose r a' hclose' hNear' hu)
        omega
      rcases S.eq_empty_or_nonempty with he | hne
      · exact Or.inl ((hamming_emptyFamily_homology_isZero r (n - 1) he).of_iso (integralSingularHomologyIso (n - 1) e))
      · let : ContractibleSpace (geometricRealization (hammingRipsComplex r (↑S : Set (Finset α)))) :=
          hammingCliqueFamily_contractible r hne hS
        let := e.contractibleSpace
        exact Or.inr ⟨hn1, inferInstance⟩
    · have h := ih S hSRlt (hSR.trans hRP) (n := n - 1) (by omega) (by omega)
        a' b' ha' hb' hskew' hclose' hNear'
      exact Or.inl (h.of_iso (integralSingularHomologyIso _ e))

/-- A Rips complex on a subset of a radius-r Hamming ball has zero integral
homology in degrees at least 2^r - 1 when a far witness exists. -/
theorem hammingRips_ball_integralHomology_isZero (D : Set (Finset α)) {y z : Finset α}
    (hr : 0 < r) (hyz : r < (y ∆ z).card) (hD : ∀ x ∈ D, (y ∆ x).card ≤ r) {n : ℕ} (hn : 2 ^ r - 1 ≤ n) :
    IsZero (integralSingularHomology n (geometricRealization (hammingRipsComplex r D))) := by
  let R := D.toFinset
  have he : (↑R : Set (Finset α)) = D := Set.coe_toFinset D
  rw [← he]
  have hBound {s : ℕ} (a b : Fin s → Finset α) (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R)
      (hs : HammingSkewPairs r a b) (hc : ∀ i j, (a i ∆ a j).card ≤ r) : s ≤ 2 ^ r - 1 :=
    closeSkewPairs_ball_le_of_skew_bound hammingSkewPairs_le a b hs hc hyz
      (fun i => hD _ (Set.mem_toFinset.mp (ha i))) (fun i => hD _ (Set.mem_toFinset.mp (hb i)))
  exact hammingRips_homologyIsZero_of_closeSkew_aux r R (2 ^ r - 1) hBound R Finset.Subset.rfl (s := 0)
    (by have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hr.ne'
        omega) (by omega) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    ⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩ (fun i => Fin.elim0 i)
    (fun _ _ i => Fin.elim0 i)

private theorem hammingRips_homologyFree_of_closeSkew_aux
    (P : Finset (Finset α)) (c : ℕ)
    (hBound : ∀ {s : ℕ} (a b : Fin s → Finset α), (∀ i, a i ∈ P) → (∀ i, b i ∈ P) →
      HammingSkewPairs r a b → (∀ i j, (a i ∆ a j).card ≤ r) → s ≤ c)
    (R : Finset (Finset α)) (hRP : R ⊆ P) {s n : ℕ} (hnc : c ≤ s + n + 1)
    (a b : Fin s → Finset α) (ha : ∀ i, a i ∈ P) (hb : ∀ i, b i ∈ P)
    (hskew : HammingSkewPairs r a b) (hclose : ∀ i j, (a i ∆ a j).card ≤ r)
    (hNear : ∀ x ∈ R, ∀ i, (a i ∆ x).card ≤ r) :
    Module.Free ℤ (integralSingularHomology n (geometricRealization (hammingRipsComplex r (↑R : Set (Finset α))))) := by
  induction R using Finset.strongInductionOn generalizing s n with
  | _ R ih =>
    by_cases hn : n = 0
    · subst n
      exact integralSingularHomology_zero_free _
    by_cases hclique : hammingCliqueFamily r R
    · let := ModuleCat.isZero_iff_subsingleton.mp
        (hamming_homology_isZero_of_cliqueFamily r hn hclique)
      infer_instance
    obtain ⟨x, hx, y, hy, hskew'⟩ := hamming_extendCloseSkew r a b hRP ha hskew hclose hclique
    let a' : Fin (s + 1) → Finset α := snocFinsets a x
    let b' : Fin (s + 1) → Finset α := snocFinsets b y
    have ha' (i : Fin (s + 1)) : a' i ∈ P := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [a', snocFinsets, Fin.snoc_last] using hRP hx
      · simpa only [a', snocFinsets, Fin.snoc_castSucc] using ha j
    have hb' (i : Fin (s + 1)) : b' i ∈ P := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [b', snocFinsets, Fin.snoc_last] using hy
      · simpa only [b', snocFinsets, Fin.snoc_castSucc] using hb j
    have hclose' := hamming_snocClose r a hclose hNear hx
    have hNear' := hamming_snocNear r a hNear x
    let v : (R : Set (Finset α)) := ⟨x, hx⟩
    let K := hammingRipsComplex r (↑R : Set (Finset α))
    let S := hammingResidualLink r R x
    have hSR : S ⊆ R := Finset.filter_subset _ _
    have hSRlt : S ⊂ R := hSR.ssubset_of_ne (fun he => (Finset.mem_filter.mp (he.symm ▸ hx)).2.1 rfl)
    have hOld := ih (R.erase x) (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans hRP)
      hnc a b ha hb hskew hclose (fun z hz => hNear z (Finset.mem_of_mem_erase hz))
    let eDel := integralSingularHomologyIso n
      (realizationHomotopyEquivOfIso (hammingResidualDeletionIso r R v))
    let := Module.Free.of_equiv' hOld eDel.toLinearEquiv.symm
    let eLink (k : ℕ) := integralSingularHomologyIso k
      (realizationHomotopyEquivOfIso (hammingResidualLinkIso r R v))
    have hAbove := hammingRips_homologyIsZero_of_closeSkew_aux r P c hBound
      S (hSR.trans hRP) hn (by omega) a' b' ha' hb' hskew' hclose' hNear'
    have hBelow := ih S hSRlt (hSR.trans hRP) (n := n - 1) (by omega)
      a' b' ha' hb' hskew' hclose' hNear'
    obtain ⟨C, hC, e, _⟩ := vertexDeletion_integralHomology_split K v hn
      (hAbove.of_iso (eLink n)) (Module.Free.of_equiv' hBelow (eLink (n - 1)).toLinearEquiv.symm)
    let A := integralSingularHomology n (geometricRealization (vertexDeletion K v))
    let : Module ℤ (A × C) := Prod.instModule
    let eProd : integralSingularHomology n (geometricRealization K) ≃ₗ[ℤ] A × C :=
      (e ≪≫ ModuleCat.biprodIsoProd A C).toLinearEquiv.toAddEquiv.toIntLinearEquiv
    exact Module.Free.of_equiv eProd.symm

/-- A Rips complex on a subset of a radius-r Hamming ball has free integral
homology in degrees at or above 2^r - 2 when a far witness exists. -/
theorem hammingRips_ball_integralHomology_free (D : Set (Finset α)) {y z : Finset α}
    (hyz : r < (y ∆ z).card) (hD : ∀ x ∈ D, (y ∆ x).card ≤ r) {n : ℕ} (hn : 2 ^ r - 1 ≤ n + 1) :
    Module.Free ℤ (integralSingularHomology n (geometricRealization (hammingRipsComplex r D))) := by
  let R := D.toFinset
  rw [← Set.coe_toFinset D]
  have hBound {s : ℕ} (a b : Fin s → Finset α) (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R)
      (hs : HammingSkewPairs r a b) (hc : ∀ i j, (a i ∆ a j).card ≤ r) : s ≤ 2 ^ r - 1 :=
    closeSkewPairs_ball_le_of_skew_bound hammingSkewPairs_le a b hs hc hyz
      (fun i => hD _ (Set.mem_toFinset.mp (ha i))) (fun i => hD _ (Set.mem_toFinset.mp (hb i)))
  exact hammingRips_homologyFree_of_closeSkew_aux r R (2 ^ r - 1) hBound R Finset.Subset.rfl (s := 0)
    (by omega) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    ⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩ (fun i => Fin.elim0 i)
    (fun _ _ i => Fin.elim0 i)

private theorem hammingResidualLink_topHomology_isZero (R : Finset (Finset α))
    (hr : 0 < r) (x : (R : Set (Finset α))) :
    IsZero (integralSingularHomology (2 ^ r - 1)
      (geometricRealization (vertexLink (hammingRipsComplex r (↑R : Set (Finset α))) x))) := by
  let S := hammingResidualLink r R x.val
  have hS : IsZero (integralSingularHomology (2 ^ r - 1)
      (geometricRealization (hammingRipsComplex r (↑S : Set (Finset α))))) := by
    by_cases h : r < Fintype.card α
    · have he : x.val ∆ (x.val ∆ (Finset.univ : Finset α)) = Finset.univ := by
        rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      apply hammingRips_ball_integralHomology_isZero r _ hr (y := x.val)
        (z := x.val ∆ Finset.univ) (by rwa [he, Finset.card_univ]) _ le_rfl
      intro v hv
      exact (Finset.mem_filter.mp hv).2.2
    · apply hamming_homology_isZero_of_cliqueFamily r (by have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hr.ne'; omega)
      intro u _ v _
      exact (Finset.card_le_univ (u ∆ v)).trans (Nat.le_of_not_gt h)
  exact hS.of_iso (integralSingularHomologyIso (2 ^ r - 1)
    (realizationHomotopyEquivOfIso (hammingResidualLinkIso r R x)))

private theorem hammingResidualLink_precedingHomology_free (R : Finset (Finset α))
    (x : (R : Set (Finset α))) :
    Module.Free ℤ (integralSingularHomology ((2 ^ r - 1) - 1)
      (geometricRealization (vertexLink (hammingRipsComplex r (↑R : Set (Finset α))) x))) := by
  let S := hammingResidualLink r R x.val
  let n := (2 ^ r - 1) - 1
  have hS : Module.Free ℤ (integralSingularHomology n
      (geometricRealization (hammingRipsComplex r (↑S : Set (Finset α))))) := by
    by_cases h : r < Fintype.card α
    · have he : x.val ∆ (x.val ∆ (Finset.univ : Finset α)) = Finset.univ := by
        rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      apply hammingRips_ball_integralHomology_free r _ (y := x.val)
        (z := x.val ∆ Finset.univ) (by rwa [he, Finset.card_univ]) _ (by dsimp [n]; omega)
      intro v hv
      exact (Finset.mem_filter.mp hv).2.2
    · by_cases hn : n = 0
      · rw [hn]
        exact integralSingularHomology_zero_free _
      · have hz := hamming_homology_isZero_of_cliqueFamily r hn (R := S)
          (fun u _ v _ => (Finset.card_le_univ (u ∆ v)).trans (Nat.le_of_not_gt h))
        let := ModuleCat.isZero_iff_subsingleton.mp hz
        infer_instance
  exact Module.Free.of_equiv' hS (integralSingularHomologyIso n
    (realizationHomotopyEquivOfIso (hammingResidualLinkIso r R x))).toLinearEquiv.symm

private theorem hammingRipsInclusion_comp {D E F : Set (Finset α)}
    (hEF : E ⊆ F) (hFD : F ⊆ D) :
    hammingRipsInclusion r hEF ≫ hammingRipsInclusion r hFD =
      hammingRipsInclusion r (hEF.trans hFD) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (x.1.map (scaleThreeVertexInclusion hEF)).map (scaleThreeVertexInclusion hFD) =
    x.1.map (scaleThreeVertexInclusion (hEF.trans hFD))
  rw [← StdSimplex.map_comp]
  rfl

private theorem hammingRipsInclusion_refl (D : Set (Finset α)) :
    hammingRipsInclusion r (Set.Subset.rfl : D ⊆ D) = 𝟙 _ := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact StdSimplex.map_id x.1

private theorem hammingRipsInclusion_erase_topHomology_split (R : Finset (Finset α))
    (hr : 0 < r) (x : (R : Set (Finset α))) :
    IsSplitMono ((integralHomologyFunctor (2 ^ r - 1)).map
      (hammingRipsInclusion r (Finset.erase_subset x.val R : (↑(R.erase x.val) : Set (Finset α)) ⊆ R))) := by
  let K := hammingRipsComplex r (↑R : Set (Finset α))
  let e := hammingResidualDeletionIso r R x
  let I : TopCat.of (geometricRealization (vertexDeletion K x)) ≅
      TopCat.of (geometricRealization (hammingRipsComplex r (↑(R.erase x.val) : Set (Finset α)))) :=
    TopCat.isoOfHomeo (realizationHomeomorphOfIso e)
  let i := I.hom
  let f := hammingRipsInclusion r (Finset.erase_subset x.val R :
    (↑(R.erase x.val) : Set (Finset α)) ⊆ R)
  have he : i ≫ f =
      TopCat.ofHom (realizationMap (fun v : {v : (R : Set (Finset α)) // v ≠ x} => v.val)
        (fun T (hT : T ∈ vertexDeletion K x) => hT)) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    change (q.1.map e.toEquiv).map (scaleThreeVertexInclusion _) =
      q.1.map (fun v : {v : (R : Set (Finset α)) // v ≠ x} => v.val)
    rw [← StdSimplex.map_comp]
    rfl
  let m := 2 ^ r - 1
  let H := integralHomologyFunctor m
  have hm : m ≠ 0 := by
    have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hr.ne'
    dsimp [m]
    omega
  obtain ⟨C, _, e', hsplit⟩ := vertexDeletion_integralHomology_split K x hm
    (hammingResidualLink_topHomology_isZero r R hr x)
    (hammingResidualLink_precedingHomology_free r R x)
  refine IsSplitMono.mk' ⟨e'.hom ≫ biprod.fst ≫ H.map i, ?_⟩
  have hcomp : H.map i ≫ H.map f ≫ e'.hom = biprod.inl := by
    rw [← Category.assoc, ← H.map_comp, he]
    exact hsplit
  have hI : H.map I.inv ≫ H.map i = 𝟙 _ := by simp [i, ← H.map_comp]
  change H.map f ≫ e'.hom ≫ biprod.fst ≫ H.map i = 𝟙 _
  calc
    _ = H.map I.inv ≫ (H.map i ≫ H.map f ≫ e'.hom) ≫ biprod.fst ≫ H.map i := by
      simp only [Category.assoc, ← Category.assoc (H.map I.inv) (H.map i), hI, Category.id_comp]
    _ = 𝟙 _ := by
      rw [hcomp, ← Category.assoc biprod.inl biprod.fst, biprod.inl_fst, Category.id_comp]
      exact hI

private theorem hammingRipsInclusion_finset_topHomology_split (hr : 0 < r) (R : Finset (Finset α)) :
    ∀ (T : Finset (Finset α)) (h : T ⊆ R),
      IsSplitMono ((integralHomologyFunctor (2 ^ r - 1)).map
        (hammingRipsInclusion r (h : (↑T : Set (Finset α)) ⊆ (↑R : Set (Finset α))))) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro T h
    by_cases he : T = R
    · subst T
      rw [hammingRipsInclusion_refl, (integralHomologyFunctor (2 ^ r - 1)).map_id]
      infer_instance
    · have hnot : ¬ R ⊆ T := fun hRT => he (Finset.Subset.antisymm h hRT)
      obtain ⟨x, hx, hxT⟩ := Finset.not_subset.mp hnot
      have hT : T ⊆ R.erase x :=
        fun y hy => Finset.mem_erase.mpr ⟨fun e => hxT (e ▸ hy), h hy⟩
      let i := hammingRipsInclusion r (hT : (↑T : Set (Finset α)) ⊆ (↑(R.erase x) : Set (Finset α)))
      let f := hammingRipsInclusion r (Finset.erase_subset x R :
        (↑(R.erase x) : Set (Finset α)) ⊆ (↑R : Set (Finset α)))
      let : IsSplitMono ((integralHomologyFunctor (2 ^ r - 1)).map i) := ih (R.erase x) (Finset.erase_ssubset hx) T hT
      let : IsSplitMono ((integralHomologyFunctor (2 ^ r - 1)).map f) := hammingRipsInclusion_erase_topHomology_split r R hr ⟨x, hx⟩
      have hcomp : i ≫ f = hammingRipsInclusion r (h : (↑T : Set (Finset α)) ⊆ (↑R : Set (Finset α))) :=
        hammingRipsInclusion_comp r _ _
      rw [← hcomp, (integralHomologyFunctor (2 ^ r - 1)).map_comp]
      infer_instance

/-- Inclusion of Hamming vertex subsets induces a split injection on integral
homology in degree 2^r - 1 at every positive integer scale r. -/
theorem hammingRipsInclusion_topHomology_split (hr : 0 < r) {E : Set (Finset α)} (h : E ⊆ D) :
    IsSplitMono (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 ^ r - 1)).obj
      (ModuleCat.of ℤ ℤ)).map (hammingRipsInclusion r h)) := by
  have hfin : E.toFinset ⊆ D.toFinset := fun x hx => Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hx))
  have transport {R T : Set (Finset α)} (hR : (↑D.toFinset : Set (Finset α)) = R)
      (hT : (↑E.toFinset : Set (Finset α)) = T) (hTR : T ⊆ R) :
      IsSplitMono ((integralHomologyFunctor (2 ^ r - 1)).map (hammingRipsInclusion r hTR)) := by
    subst R
    subst T
    exact hammingRipsInclusion_finset_topHomology_split r hr D.toFinset E.toFinset hfin
  exact transport (Set.coe_toFinset D) (Set.coe_toFinset E) h

/-- The integral homology inclusion in degree 2^r - 1 is injective. -/
theorem hammingRipsInclusion_topHomology_mono (hr : 0 < r) {E : Set (Finset α)} (h : E ⊆ D) :
    Mono ((integralHomologyFunctor (2 ^ r - 1)).map (hammingRipsInclusion r h)) := by
  let := hammingRipsInclusion_topHomology_split r hr h
  infer_instance

end
end DaisyRips
