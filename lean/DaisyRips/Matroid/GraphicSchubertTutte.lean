/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ParallelPairCoreTutte
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open Set
open scoped Classical Matroid BigOperators

namespace DaisyRips

/-- Graphic representability via the unsigned vertex-edge incidence matrix
over the two-element field. Repeated endpoint pairs give parallel edges
and coincident endpoints give loops. -/
def IsGraphicMatroid {α : Type u} (M : Matroid α) : Prop :=
  ∃ (V : Type u) (ends : α → V × V),
    ∀ X ⊆ M.E, M.Indep X ↔
      LinearIndepOn (ZMod 2)
        (fun a => (Pi.single (ends a).1 1 + Pi.single (ends a).2 1 : V → ZMod 2)) X

/-- The Schubert condition is that the cyclic flats form a chain. -/
def IsSchubertMatroid {α : Type*} (M : Matroid α) : Prop :=
  ∀ ⦃F G⦄, matroidIsCyclicFlat M F → matroidIsCyclicFlat M G → F ⊆ G ∨ G ⊆ F

/-- The Schubert chain condition passes to minors. -/
theorem IsSchubertMatroid.of_minor {α : Type*} {M N : Matroid α}
    (hM : IsSchubertMatroid M) (hNM : N ≤m M) : IsSchubertMatroid N := by
  obtain ⟨f, _, hf⟩ := matroidCyclicFlats_lift_of_minor hNM
  intro F G hF hG
  have recover {X Y : Set α} (hX : matroidIsCyclicFlat N X)
      (hY : matroidIsCyclicFlat N Y) (hXY : f X ⊆ f Y) : X ⊆ Y := by
    rw [← (hf X hX).2, ← (hf Y hY).2]
    exact Set.inter_subset_inter_left _ hXY
  exact (hM (hf F hF).1 (hf G hG).1).imp (recover hF hG) (recover hG hF)

private theorem IsGraphicMatroid.delete {α : Type*} {M : Matroid α}
    (hM : IsGraphicMatroid M) (D : Set α) : IsGraphicMatroid (M ＼ D) := by
  obtain ⟨V, ends, h⟩ := hM
  refine ⟨V, ends, fun X hX => ?_⟩
  change X ⊆ M.E \ D at hX
  rw [Matroid.delete_eq_restrict, Matroid.restrict_indep_iff, and_iff_left hX]
  exact h X (hX.trans Set.sdiff_subset)

set_option maxHeartbeats 1000000 in
private theorem IsGraphicMatroid.contractElem {α : Type*} {M : Matroid α}
    (hM : IsGraphicMatroid M) (e : α) : IsGraphicMatroid (M ／ {e}) := by
  by_cases hE : e ∈ M.E
  · by_cases hloop : M.IsLoop e
    · rw [Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hloop)]
      exact hM.delete _
    have he := (Matroid.not_isLoop_iff hE).mp hloop
    obtain ⟨V, ends, h⟩ := hM
    let a := (ends e).1
    let b := (ends e).2
    let v (i : α) : V → ZMod 2 := Pi.single (ends i).1 1 + Pi.single (ends i).2 1
    have nonzero : v e ≠ 0 := by
      have hli := (h {e} (Set.singleton_subset_iff.mpr hE)).mp he.indep
      simpa only [linearIndepOn_singleton_iff, v] using hli
    have addSelf (z : ZMod 2) : z + z = 0 := by
      rw [← mul_two, show (2 : ZMod 2) = 0 by decide, mul_zero]
    have hab : a ≠ b := by
      intro heq
      apply nonzero
      funext i
      change (Pi.single a 1 : V → ZMod 2) i + (Pi.single b 1 : V → ZMod 2) i = 0
      rw [heq, addSelf]
    let W := {i : V // i ≠ b}
    let : DecidableEq W := Classical.decEq W
    let merge (i : V) : W := if hi : i = b then ⟨a, hab⟩ else ⟨i, hi⟩
    let f : (V → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
      { toFun := fun x i => x i.val + if i.val = a then x b else 0
        map_add' := by
          intro x y
          funext i
          by_cases hi : i.val = a
          · simp [hi]
            abel
          · simp [hi]
        map_smul' := by
          intro r x
          funext i
          by_cases hi : i.val = a <;> simp [hi, mul_add] }
    have hsingle (j : V) : f (Pi.single j 1) = Pi.single (merge j) 1 := by
      funext i
      change (Pi.single j 1 : V → ZMod 2) i.val +
        (if i.val = a then (Pi.single j 1 : V → ZMod 2) b else 0) =
        (Pi.single (merge j) 1 : W → ZMod 2) i
      by_cases hj : j = b
      · subst j
        simp [merge, Pi.single_apply, i.prop]
        congr 1
        exact propext ⟨fun h => Subtype.ext (show i.val = (⟨a, hab⟩ : W).val from h),
          congrArg Subtype.val⟩
      · simp [merge, Pi.single_apply, hj]
        congr 1
        exact propext ⟨fun h => Subtype.ext (show i.val = (⟨j, hj⟩ : W).val from h),
          congrArg Subtype.val⟩
    have hv (i : α) : f (v i) = Pi.single (merge (ends i).1) 1 + Pi.single (merge (ends i).2) 1 := by
      simp [v, hsingle]
    have he0 : f (v e) = 0 := by
      rw [hv]
      funext i
      change (Pi.single (merge a) 1 : W → ZMod 2) i + (Pi.single (merge b) 1 : W → ZMod 2) i = 0
      simp [merge, hab, addSelf]
    have hker : LinearMap.ker f = Submodule.span (ZMod 2) {v e} := by
      ext z
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hz
        refine ⟨z b, ?_⟩
        funext i
        change z b * ((Pi.single a 1 : V → ZMod 2) i + (Pi.single b 1 : V → ZMod 2) i) = z i
        by_cases hi : i = b
        · subst i
          simp [hab]
        have hzi := congrFun hz ⟨i, hi⟩
        change z i + (if i = a then z b else 0) = 0 at hzi
        by_cases hia : i = a
        · have hzi' : z i + z b = 0 := by simpa [hia] using hzi
          have hz' : z i = z b := add_right_cancel (hzi'.trans (addSelf _).symm)
          simpa [Pi.single_apply, hia, hab] using hz'.symm
        · simp [hia] at hzi
          simp [hi, hia, hzi]
      · rintro ⟨r, rfl⟩
        simp [he0]
    refine ⟨W, fun i => (merge (ends i).1, merge (ends i).2), fun X hX => ?_⟩
    have hxe : e ∉ X := fun hx => (hX hx).2 (by simp)
    have hcover : insert e X ⊆ M.E := Set.insert_subset hE (hX.trans Set.sdiff_subset)
    have hdisj : Disjoint X ({e} : Set α) := Set.disjoint_singleton_right.mpr hxe
    rw [he.indep.contract_indep_iff, and_iff_right hdisj, Set.union_singleton, h _ hcover,
      linearIndepOn_insert hxe]
    have hrewrite : (f ∘ v) = fun i => Pi.single (merge (ends i).1) 1 + Pi.single (merge (ends i).2) 1 :=
      funext hv
    change (LinearIndepOn _ v X ∧ v e ∉ Submodule.span _ (v '' X)) ↔
      LinearIndepOn (ZMod 2)
        (fun i => (Pi.single (merge (ends i).1) 1 : W → ZMod 2) + Pi.single (merge (ends i).2) 1) X
    rw [← hrewrite]
    constructor
    · rintro ⟨hli, hspan⟩
      have hd : Disjoint (Submodule.span (ZMod 2) (v '' X)) (LinearMap.ker f) := by
        rw [hker, Submodule.disjoint_span_singleton' nonzero]
        exact hspan
      exact (f.linearIndepOn_iff_of_injOn (LinearMap.injOn_of_disjoint_ker
        le_rfl hd)).mpr hli
    · intro hli
      refine ⟨hli.of_comp f, ?_⟩
      intro hspan
      obtain ⟨w, hw, hwe⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hspan
      have zero : Finsupp.linearCombination (ZMod 2) (f ∘ v) w = 0 := by
        rw [← Finsupp.apply_linearCombination, hwe, he0]
      have hz := (linearIndepOn_iff.mp hli) w hw zero
      exact nonzero (by simpa [hz] using hwe.symm)
  · rw [Matroid.contractElem_eq_self hE]
    exact hM

/-- Graphic representability is preserved by minors. -/
theorem IsGraphicMatroid.of_minor {α : Type*} [Fintype α] {M N : Matroid α}
    (hM : IsGraphicMatroid M) (hNM : N ≤m M) : IsGraphicMatroid N := by
  obtain ⟨C, D, rfl⟩ := hNM
  suffices h : IsGraphicMatroid (M ／ C) from h.delete D
  rw [← Set.coe_toFinset C]
  induction C.toFinset using Finset.induction_on with
  | empty => simpa
  | insert e s he ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Set.union_comm, ← M.contract_contract]
    exact ih.contractElem e

/-- Graphic Schubert matroids are closed under taking minors. -/
theorem isGraphicSchubert_of_minor {α : Type*} [Fintype α] {M N : Matroid α}
    (hG : IsGraphicMatroid M) (hS : IsSchubertMatroid M) (hNM : N ≤m M) :
    IsGraphicMatroid N ∧ IsSchubertMatroid N :=
  ⟨hG.of_minor hNM, hS.of_minor hNM⟩

private theorem indep_iff_cyclicFlat_encard {α : Type*} [Fintype α] {M : Matroid α}
    {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ ∀ F, matroidIsCyclicFlat M F → (X ∩ F).encard ≤ M.eRk F := by
  constructor
  · intro h F _
    have hi := h.subset (Set.inter_subset_left : X ∩ F ⊆ X)
    exact hi.isBasis_self.encard_eq_eRk.trans_le (M.eRk_mono Set.inter_subset_right)
  · intro h
    apply (M.indep_iff_eRk_eq_encard_of_finite (Set.toFinite X)).mpr
    apply (M.eRk_le_encard X).antisymm
    rw [matroid_eRk_eq_cyclicFlatOfSubset_expression M hX, ← Set.encard_sdiff_add_encard_inter X
      (matroidCyclicFlatOfSubset M X), add_comm ((X \ matroidCyclicFlatOfSubset M X).encard)]
    exact add_le_add (h _ (matroidIsCyclicFlat_cyclicFlatOfSubset M hX)) le_rfl

private abbrev CyclicFlats {α : Type*} (M : Matroid α) := {F : Set α // matroidIsCyclicFlat M F}

private theorem exists_basis_adapted {α : Type*} [Fintype α] {M : Matroid α}
    (hM : IsSchubertMatroid M) :
    ∃ B, M.IsBase B ∧ ∀ F, matroidIsCyclicFlat M F → M.IsBasis (B ∩ F) F := by
  have aux (s : Finset (CyclicFlats M)) (R : Set α) (hR : R ⊆ M.E)
      (hsR : ∀ F ∈ s, (F : Set α) ⊆ R) :
      ∃ I, M.IsBasis I R ∧ ∀ F ∈ s, M.IsBasis (I ∩ (F : Set α)) (F : Set α) := by
    induction s using Finset.strongInductionOn generalizing R with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image s
          (fun F => (F : Set α).ncard) hs
        have hle (F : CyclicFlats M) (hF : F ∈ s) : (F : Set α) ⊆ (G : Set α) := by
          rcases hM F.prop G.prop with h | h
          · exact h
          · exact (Set.eq_of_subset_of_ncard_le h (hmax _ hF)).ge
        obtain ⟨J, hJ, hRest⟩ := ih (s.erase G) (Finset.erase_ssubset hG)
          (G : Set α) ((hsR G hG).trans hR) (fun F hF => hle F (Finset.mem_of_mem_erase hF))
        obtain ⟨I, hI, he⟩ := hJ.exists_isBasis_inter_eq_of_superset (hsR G hG) hR
        refine ⟨I, hI, ?_⟩
        intro F hF
        by_cases h : F = G
        · subst F
          rw [he]
          exact hJ
        · have he' : I ∩ (F : Set α) = J ∩ (F : Set α) := by
            rw [← he, Set.inter_assoc, Set.inter_eq_self_of_subset_right (hle F hF)]
          rw [he']
          exact hRest F (Finset.mem_erase.mpr ⟨h, hF⟩)
      · obtain ⟨I, hI⟩ := M.exists_isBasis R hR
        exact ⟨I, hI, fun F hF => (hs ⟨F, hF⟩).elim⟩
  let : Fintype (CyclicFlats M) := Fintype.ofFinite _
  obtain ⟨B, hB, h⟩ := aux Finset.univ M.E Set.Subset.rfl (fun F _ => F.prop.1.subset_ground)
  exact ⟨B, (Matroid.isBasis_ground_iff).mp hB, fun F hF => h ⟨F, hF⟩ (Finset.mem_univ _)⟩

private theorem exists_min_cyclicFlat {α : Type*} [Fintype α] {M : Matroid α}
    (hM : IsSchubertMatroid M) (hcyc : matroidIsCyclic M M.E) {x : α} (hx : x ∈ M.E) :
    ∃ F, matroidIsCyclicFlat M F ∧ x ∈ F ∧
      ∀ G, matroidIsCyclicFlat M G → x ∈ G → F ⊆ G := by
  let R : Set (Set α) := {F | matroidIsCyclicFlat M F ∧ x ∈ F}
  have hR : R.Nonempty := ⟨M.E, ⟨M.ground_isFlat, hcyc⟩, hx⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image R.toFinset Set.ncard
    (by simpa only [Set.toFinset_nonempty] using hR)
  have hF' := Set.mem_toFinset.mp hF
  refine ⟨F, hF'.1, hF'.2, ?_⟩
  intro G hG hxG
  rcases hM hF'.1 hG with h | h
  · exact h
  · exact (Set.eq_of_subset_of_ncard_le h
      (hmin _ (Set.mem_toFinset.mpr (show G ∈ R from ⟨hG, hxG⟩)))).ge

private theorem exists_nonbasis_in_cyclicFlat_difference {α : Type*} {M : Matroid α}
    {B F G : Set α} (hB : M.Indep B) (hBF : M.IsBasis (B ∩ F) F)
    (hG : matroidIsCyclic M G) (hlt : F ⊂ G) : ((G \ F) \ B).Nonempty := by
  by_contra hn
  have hsub : G \ F ⊆ B := fun x hx => by
    by_contra hnB
    exact hn ⟨x, hx, hnB⟩
  obtain ⟨x, hxG, hxF⟩ := Set.not_subset.mp hlt.not_ge
  have hxB := hsub ⟨hxG, hxF⟩
  obtain ⟨C, hCG, hC, hxC⟩ := hG x hxG
  have hclose : C \ {x} ⊆ M.closure (B \ {x}) := by
    intro y hy
    by_cases hyF : y ∈ F
    · exact M.closure_mono (show B ∩ F ⊆ B \ {x} from fun z hz => ⟨hz.1, fun h => hxF (h ▸ hz.2)⟩)
        (hBF.subset_closure hyF)
    · exact M.subset_closure _ (Set.sdiff_subset.trans hB.subset_ground)
        ⟨hsub ⟨hCG hy.1, hyF⟩, hy.2⟩
  exact (hB.notMem_closure_sdiff_of_mem hxB)
    (M.closure_subset_closure_of_subset_closure hclose (hC.mem_closure_sdiff_singleton_of_mem hxC))

private theorem circuit_of_minimum_cyclicFlat {α : Type*} [Fintype α] {M : Matroid α}
    {B F : Set α}
    (hBasis : ∀ G, matroidIsCyclicFlat M G → M.IsBasis (B ∩ G) G)
    (hF : matroidIsCyclicFlat M F) {x : α} (hxF : x ∈ F) (hxB : x ∉ B)
    (hmin : ∀ G, matroidIsCyclicFlat M G → x ∈ G → F ⊆ G) :
    M.IsCircuit (insert x (B ∩ F)) := by
  have hI := hBasis F hF
  have hxI : x ∉ B ∩ F := fun h => hxB h.1
  apply Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
  refine ⟨hI.indep.insert_dep_iff.mpr ⟨hI.subset_closure hxF, hxI⟩, ?_⟩
  intro b hb
  by_cases he : b = x
  · subst b
    simpa [hxI] using hI.indep
  have hbF : b ∈ B ∩ F := hb.resolve_left he
  let S := (B ∩ F) \ {b}
  rw [← Set.insert_sdiff_singleton_comm (Ne.symm (show b ≠ x from he))]
  apply (indep_iff_cyclicFlat_encard (Set.insert_subset (hF.1.subset_ground hxF)
    (Set.sdiff_subset.trans hI.indep.subset_ground))).mpr
  intro G hG
  by_cases hxG : x ∈ G
  · have hbG := hmin G hG hxG hbF.2
    have hSG : S ⊆ (B ∩ G) \ {b} :=
      fun z hz => ⟨⟨hz.1.1, hmin G hG hxG hz.1.2⟩, hz.2⟩
    have hIns : insert x S ⊆ insert x ((B ∩ G) \ {b}) :=
      Set.insert_subset (Set.mem_insert _ _) (hSG.trans (Set.subset_insert _ _))
    have hbound := Set.encard_mono
      ((Set.inter_subset_left : insert x S ∩ G ⊆ insert x S).trans hIns)
    refine hbound.trans ?_
    have hxS : x ∉ (B ∩ G) \ {b} := fun hx => hxB hx.1.1
    rw [Set.encard_insert_of_notMem hxS,
      Set.encard_sdiff_singleton_add_one (show b ∈ B ∩ G from ⟨hbF.1, hbG⟩),
      (hBasis G hG).encard_eq_eRk]
  · have hsub : insert x S ∩ G ⊆ B ∩ G := fun z hz =>
      ⟨(hz.1.resolve_left (fun h => hxG (h ▸ hz.2))).1.1, hz.2⟩
    exact (Set.encard_mono hsub).trans_eq (hBasis G hG).encard_eq_eRk

private theorem binary_circuit_sum_zero {α : Type*} [Fintype α] {M : Matroid α}
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (v : α → W)
    (hv : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn (ZMod 2) v X)
    {C : Set α} (hC : M.IsCircuit C) : ∑ a ∈ C.toFinset, v a = 0 := by
  have hn : ¬ LinearIndepOn (ZMod 2) v C := fun h => hC.not_indep ((hv C hC.subset_ground).mpr h)
  rw [linearIndepOn_iff'] at hn
  push Not at hn
  obtain ⟨s, g, hs, hsum, a, ha, hag⟩ := hn
  let t := s.filter fun b => g b ≠ 0
  have ht : (t : Set α) ⊆ C := (Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hs
  have hat : a ∈ t := Finset.mem_filter.mpr ⟨ha, hag⟩
  have hzero : ∑ b ∈ t, g b • v b = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · exact hsum
    · intro b hb hbt
      have hg : g b = 0 := by simpa [t, hb] using hbt
      simp [hg]
  have he : (t : Set α) = C := by
    by_contra hne
    have hi := hC.ssubset_indep (ht.ssubset_of_ne hne)
    have hli := (hv _ (ht.trans hC.subset_ground)).mp hi
    exact hag (linearIndepOn_iff'.mp hli t g Set.Subset.rfl hzero a hat)
  have htf : t = C.toFinset := by
    ext b
    simp [← he]
  rw [← htf, ← hzero]
  apply Finset.sum_congr rfl
  intro b hb
  have hz : g b ≠ 0 := (Finset.mem_filter.mp hb).2
  have h1 : g b = 1 := by
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (hcases _).resolve_left hz
  simp [h1]


/-- In a loopless binary matroid with cyclic ground and a chain of cyclic
flats, there is at most one nonendpoint cyclic flat. -/
private theorem atMostOneProperCyclicFlat_of_binary_schubert {α : Type*} [Fintype α]
    {M : Matroid α} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (v : α → W)
    (hv : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn (ZMod 2) v X)
    (hM : IsSchubertMatroid M) (hcyc : matroidIsCyclic M M.E)
    (hloop : ∀ ⦃x⦄, x ∈ M.E → M.IsNonloop x) :
    HasAtMostOneProperCyclicFlat M := by
  obtain ⟨B, hB, hBasis⟩ := exists_basis_adapted hM
  have hexcl {F G : Set α} (hF : matroidIsCyclicFlat M F) (hG : matroidIsCyclicFlat M G)
      (hne : F.Nonempty) (hlt : F ⊂ G) (hgE : G ≠ M.E) : False := by
    obtain ⟨y, ⟨hyG, hyF⟩, hyB⟩ :=
      exists_nonbasis_in_cyclicFlat_difference hB.indep (hBasis F hF) hG.2 hlt
    obtain ⟨z, ⟨hzE, hzG⟩, hzB⟩ :=
      exists_nonbasis_in_cyclicFlat_difference hB.indep (hBasis G hG) hcyc
        (hG.1.subset_ground.ssubset_of_ne hgE)
    have hyz : y ≠ z := fun he => hzG (he ▸ hyG)
    obtain ⟨Y, hY, hyY, hYmin⟩ := exists_min_cyclicFlat hM hcyc (hG.1.subset_ground hyG)
    obtain ⟨Z, hZ, hzZ, hZmin⟩ := exists_min_cyclicFlat hM hcyc hzE
    have hYG := hYmin G hG hyG
    have hfY : F ⊆ Y := (hM hF hY).resolve_right (fun hs => hyF (hs hyY))
    have hgZ : G ⊆ Z := (hM hG hZ).resolve_right (fun hs => hzG (hs hzZ))
    have hyzSub := hYG.trans hgZ
    have hFbase : (B ∩ F).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      refine Set.nonempty_iff_ne_empty.mpr fun h => ?_
      have hxcl := (hBasis F hF).subset_closure hx
      rw [h, M.closure_empty] at hxcl
      exact (hloop (hF.1.subset_ground hx)).not_isLoop hxcl
    obtain ⟨a, haB, haF⟩ := hFbase
    obtain ⟨b, ⟨hbB, hbY⟩, hbF⟩ := Set.not_subset.mp
      (show ¬ B ∩ Y ⊆ F from fun h =>
        hyF (hF.1.closure ▸ M.closure_mono h ((hBasis Y hY).subset_closure hyY)))
    have hab : a ≠ b := fun he => hbF (he ▸ haF)
    have haY := hfY haF
    let T := (B ∩ Z) \ (B ∩ Y)
    let X := insert y (insert z T)
    have hyT : y ∉ T := fun h => hyB h.1.1
    have hzT : z ∉ T := fun h => hzB h.1.1
    have hTE : T ⊆ M.E := Set.sdiff_subset.trans (Set.inter_subset_left.trans hB.subset_ground)
    have hXE : X ⊆ M.E :=
      Set.insert_subset (hG.1.subset_ground hyG) (Set.insert_subset hzE hTE)
    have hXi : M.Indep X := (indep_iff_cyclicFlat_encard hXE).mpr fun L hL => by
      by_cases ht : y ∈ L ∨ z ∈ L
      · have hyL : Y ⊆ L := ht.elim (hYmin L hL) (fun hz => hyzSub.trans (hZmin L hL hz))
        have hPair : ({a, b} : Set α) ⊆ B ∩ L :=
          Set.insert_subset ⟨haB, hyL haY⟩ (Set.singleton_subset_iff.mpr ⟨hbB, hyL hbY⟩)
        let D := (B ∩ L) \ {a, b}
        have hsub : X ∩ L ⊆ insert y (insert z D) := by
          intro w hw
          rcases hw.1 with rfl | rfl | hwT
          · exact Set.mem_insert _ _
          · exact Or.inr (Set.mem_insert _ _)
          · refine Or.inr (Or.inr ⟨⟨hwT.1.1, hw.2⟩, ?_⟩)
            exact fun hw' => hwT.2
              (hw'.elim (fun h => h.symm ▸ ⟨haB, haY⟩) (fun h => h.symm ▸ ⟨hbB, hbY⟩))
        refine (Set.encard_mono hsub).trans ?_
        rw [Set.encard_insert_of_notMem (show y ∉ insert z D from fun h =>
          h.elim hyz (fun h => hyB h.1.1)),
          Set.encard_insert_of_notMem (show z ∉ D from fun h => hzB h.1.1),
          add_assoc, show (1 + 1 : ℕ∞) = 2 by decide, ← Set.encard_pair hab]
        exact ((Set.encard_sdiff_add_encard_of_subset hPair).trans
          (hBasis L hL).encard_eq_eRk).le
      · have hh : X ∩ L ⊆ B ∩ L := by
          intro w hw
          rcases hw.1 with rfl | rfl | hwT
          · exact (ht (Or.inl hw.2)).elim
          · exact (ht (Or.inr hw.2)).elim
          · exact ⟨hwT.1.1, hw.2⟩
        exact (Set.encard_mono hh).trans_eq (hBasis L hL).encard_eq_eRk
    have hCy := circuit_of_minimum_cyclicFlat hBasis hY hyY hyB hYmin
    have hCz := circuit_of_minimum_cyclicFlat hBasis hZ hzZ hzB hZmin
    have hSumY := binary_circuit_sum_zero v hv hCy
    have hSumZ := binary_circuit_sum_zero v hv hCz
    have hyBy : y ∉ B ∩ Y := fun h => hyB h.1
    have hzBz : z ∉ B ∩ Z := fun h => hzB h.1
    simp only [Set.toFinset_insert, Finset.sum_insert, Set.mem_toFinset, hyBy,
      not_false_eq_true] at hSumY
    simp only [Set.toFinset_insert, Finset.sum_insert, Set.mem_toFinset, hzBz,
      not_false_eq_true] at hSumZ
    have hTsplit : (∑ x ∈ T.toFinset, v x) + (∑ x ∈ (B ∩ Y).toFinset, v x) =
        ∑ x ∈ (B ∩ Z).toFinset, v x := by
      have hs : (B ∩ Y).toFinset ⊆ (B ∩ Z).toFinset :=
        Set.toFinset_subset_toFinset.mpr (Set.inter_subset_inter_right _ hyzSub)
      simpa only [T, Set.toFinset_sdiff] using Finset.sum_sdiff (f := v) hs
    have hdouble (w : W) : w + w = 0 := by
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
    have hvy : v y = ∑ x ∈ (B ∩ Y).toFinset, v x := by
      calc
        _ = v y + ((∑ x ∈ (B ∩ Y).toFinset, v x) + (∑ x ∈ (B ∩ Y).toFinset, v x)) := by
          rw [hdouble, add_zero]
        _ = _ := by rw [← add_assoc, hSumY, zero_add]
    have hSumX : ∑ x ∈ X.toFinset, v x = 0 := by
      change ∑ x ∈ (insert y (insert z T)).toFinset, v x = 0
      simp only [Set.toFinset_insert, Finset.sum_insert, Set.mem_toFinset, Finset.mem_insert,
        hyz, hyT, hzT, or_false, not_false_eq_true, hvy]
      rw [← hTsplit] at hSumZ
      simpa only [add_comm, add_left_comm, add_assoc] using hSumZ
    have hli := (hv X hXE).mp hXi
    have hz₀ : (1 : ZMod 2) = 0 := linearIndepOn_iff'.mp hli X.toFinset (fun _ => 1)
      (by simp) (by simpa only [one_smul] using hSumX) y (by simp [X])
    exact one_ne_zero hz₀
  intro F hF G hG
  rcases hM hF.1 hG.1 with h | h
  · by_contra hn
    exact hexcl hF.1 hG.1 (Set.nonempty_iff_ne_empty.mpr hF.2.1) (h.ssubset_of_ne hn) hG.2.2
  · by_contra hn
    exact hexcl hG.1 hF.1 (Set.nonempty_iff_ne_empty.mpr hG.2.1) (h.ssubset_of_ne (Ne.symm hn)) hF.2.2

/-- The reduced core of a graphic Schubert matroid has at most one proper
cyclic flat. The proof uses the binary incidence representation. -/
theorem hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert {α : Type*}
    [Fintype α] (M : Matroid α) (hgraphic : IsGraphicMatroid M) (hschubert : IsSchubertMatroid M) :
    HasAtMostOneProperCyclicFlat (matroidReducedCore M) := by
  obtain ⟨V, ends, h⟩ := hgraphic
  let v (a : α) : V → ZMod 2 := Pi.single (ends a).1 1 + Pi.single (ends a).2 1
  have hs : IsSchubertMatroid (matroidReducedCore M) := by
    intro F G hF hG
    exact matroidReducedCore_cyclicFlats_comparable M (fun _ _ hA hB => hschubert hA hB) hF hG
  apply atMostOneProperCyclicFlat_of_binary_schubert v _ hs
    (matroidReducedCore_cyclic_ground M) (fun _ hx => matroidReducedCore_isNonloop M hx)
  intro X hx
  rw [matroidReducedCore_eq_ground_restrict] at hx ⊢
  change X ⊆ (M.E \ M.loops) \ M.coloops at hx
  rw [Matroid.restrict_indep_iff, and_iff_left hx]
  exact h X (hx.trans (Set.sdiff_subset.trans Set.sdiff_subset))

/-- The bases of the reduced core of a graphic Schubert matroid are
described by a single capacity constraint. -/
theorem graphicSchubert_reducedCore_singleBaseConstraint {α : Type*} [Fintype α]
    (M : Matroid α) (hgraphic : IsGraphicMatroid M) (hschubert : IsSchubertMatroid M) :
    ∃ (F : Set α) (k : ℕ), F ⊆ (matroidReducedCore M).E ∧
      ∀ B : Set α, (matroidReducedCore M).IsBase B ↔ B ⊆ (matroidReducedCore M).E ∧
        B.encard = (matroidReducedCore M).eRank ∧ (B ∩ F).encard ≤ (k : ℕ∞) := by
  let P := matroidReducedCore M
  have hOne := hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert M hgraphic hschubert
  have hChoice : ∃ F ⊆ P.E, ∀ G, matroidIsCyclicFlat P G → G = ∅ ∨ G = P.E ∨ G = F := by
    by_cases h : ∃ F, matroidIsCyclicFlat P F ∧ F ≠ ∅ ∧ F ≠ P.E
    · obtain ⟨F, hF⟩ := h
      exact ⟨F, hF.1.1.subset_ground, fun G hG => (em (G = ∅)).elim Or.inl fun he =>
        Or.inr ((em (G = P.E)).elim Or.inl fun he' => Or.inr (hOne ⟨hG, he, he'⟩ hF))⟩
    · exact ⟨∅, Set.empty_subset _, fun G hG => (em (G = ∅)).elim Or.inl fun he =>
        Or.inr (Or.inl (not_not.mp (fun he' => h ⟨G, hG, he, he'⟩)))⟩
  obtain ⟨F, hF, hClass⟩ := hChoice
  refine ⟨F, (P.eRk F).toNat, hF, ?_⟩
  intro B
  change P.IsBase B ↔ B ⊆ P.E ∧ B.encard = P.eRank ∧ (B ∩ F).encard ≤ ↑(P.eRk F).toNat
  rw [ENat.natCast_toNat (P.isRkFinite_of_finite (Set.toFinite F)).eRk_lt_top.ne]
  constructor
  · intro hB
    have hi := hB.indep.subset (Set.inter_subset_left : B ∩ F ⊆ B)
    exact ⟨hB.subset_ground, hB.encard_eq_eRank,
      hi.isBasis_self.encard_eq_eRk.trans_le (P.eRk_mono Set.inter_subset_right)⟩
  · rintro ⟨hB, he, hb⟩
    have hi := (indep_iff_cyclicFlat_encard hB).mpr fun G hG => by
      rcases hClass G hG with rfl | rfl | rfl
      · simp
      · simpa only [Set.inter_eq_self_of_subset_left hB, P.eRk_ground] using he.le
      · exact hb
    exact hi.isBase_of_eRk_ge (Set.toFinite B) (he.symm.trans hi.isBasis_self.encard_eq_eRk).le

private theorem binary_four_extensions_impossible {α : Type*} [Fintype α]
    {M : Matroid α} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (v : α → W)
    (hv : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn (ZMod 2) v X)
    (A U : Finset α) (hAU : Disjoint A U) (hU : 4 ≤ U.card)
    (hb : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → M.IsBase (insert x (insert y (A : Set α)))) :
    False := by
  let S := Submodule.span (ZMod 2) (v '' (A : Set α))
  let q := S.mkQ
  have hd {x : α} (hx : x ∈ U) : x ∉ (A : Set α) :=
    fun h => Finset.disjoint_left.mp hAU h hx
  have hTriple {x y z : α} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      q (v x) + q (v y) + q (v z) = 0 := by
    have hB := hb x hx y hy hxy
    have hzE := (hb x hx z hz hxz).subset_ground (Or.inr (Set.mem_insert _ _))
    have hzcl : z ∈ M.closure (insert x (insert y (A : Set α))) := by
      rwa [hB.closure_eq]
    have hzB : z ∉ insert x (insert y (A : Set α)) := by
      simp [Ne.symm hxz, Ne.symm hyz, hd hz]
    obtain ⟨C, hCsub, hC, hzC⟩ := Matroid.exists_isCircuit_of_mem_closure hzcl hzB
    have hxC : x ∈ C := by
      by_contra hn
      apply hC.not_indep ((hb y hy z hz hyz).indep.subset _)
      intro a ha
      rcases hCsub ha with rfl | rfl | rfl | h
      · exact Or.inr (Set.mem_insert _ _)
      · exact (hn ha).elim
      · exact Set.mem_insert _ _
      · exact Or.inr (Or.inr h)
    have hyC : y ∈ C := by
      by_contra hn
      apply hC.not_indep ((hb x hx z hz hxz).indep.subset _)
      intro a ha
      rcases hCsub ha with rfl | rfl | rfl | h
      · exact Or.inr (Set.mem_insert _ _)
      · exact Set.mem_insert _ _
      · exact (hn ha).elim
      · exact Or.inr (Or.inr h)
    have hSum := congrArg q (binary_circuit_sum_zero v hv hC)
    rw [map_sum, map_zero] at hSum
    let B : Finset α := {x, y, z}
    have hBC : B ⊆ C.toFinset := by
      intro a ha
      simp only [B, Finset.mem_insert, Finset.mem_singleton, Set.mem_toFinset] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact hxC
      · exact hyC
      · exact hzC
    have hRest : ∑ a ∈ C.toFinset \ B, q (v a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨haC, haB⟩ := Finset.mem_sdiff.mp ha
      have haA : a ∈ (A : Set α) := by
        rcases hCsub (Set.mem_toFinset.mp haC) with rfl | rfl | rfl | h
        · exact (haB (by simp [B])).elim
        · exact (haB (by simp [B])).elim
        · exact (haB (by simp [B])).elim
        · exact h
      exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨a, haA, rfl⟩)
    have hSplit := Finset.sum_sdiff (f := fun a => q (v a)) hBC
    rw [hRest, zero_add, hSum] at hSplit
    simpa [B, Finset.sum_insert, hxy, hxz, hyz, add_assoc] using hSplit
  obtain ⟨D, hDU, hD⟩ := Finset.exists_subset_card_eq hU
  let e := (Finset.equivFinOfCardEq hD).symm
  let a (i : Fin 4) : α := (e i).val
  have ha (i : Fin 4) : a i ∈ U := hDU (e i).prop
  have hne {i j : Fin 4} (h : i ≠ j) : a i ≠ a j :=
    fun he => h (e.injective (Subtype.ext he))
  have h012 := hTriple (ha 0) (ha 1) (ha 2) (hne (by decide)) (hne (by decide)) (hne (by decide))
  have h013 := hTriple (ha 0) (ha 1) (ha 3) (hne (by decide)) (hne (by decide)) (hne (by decide))
  have h023 := hTriple (ha 0) (ha 2) (ha 3) (hne (by decide)) (hne (by decide)) (hne (by decide))
  have heq : q (v (a 2)) = q (v (a 3)) := add_left_cancel (h012.trans h013.symm)
  rw [← heq, add_assoc, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide,
    zero_smul, add_zero] at h023
  have hB := hb (a 0) (ha 0) (a 1) (ha 1) (hne (by decide))
  have hSub : insert (a 0) (A : Set α) ⊆ insert (a 0) (insert (a 1) (A : Set α)) :=
    Set.insert_subset_insert (Set.subset_insert _ _)
  have hi := (hv _ (hSub.trans hB.subset_ground)).mp (hB.indep.subset hSub)
  exact (hi.notMem_span_of_insert (hd (ha 0))) ((Submodule.Quotient.mk_eq_zero S).mp h023)

private theorem binary_capacity_obstruction {α : Type*} [Fintype α]
    {M : Matroid α} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (v : α → W)
    (hv : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn (ZMod 2) v X)
    (F : Finset α) (hF : F ⊆ M.E.toFinset) (k : ℕ)
    (hBase : ∀ B : Finset α, M.IsBase (B : Set α) ↔
      B ⊆ M.E.toFinset ∧ B.card = M.eRank.toNat ∧ (B ∩ F).card ≤ k)
    (a b f g : ℕ) (ha : a + f ≤ F.card) (hb : b + g ≤ (M.E.toFinset \ F).card)
    (hAdd : a + b + 2 = M.eRank.toNat) (hFour : f + g = 4) (hCap : a + min f 2 ≤ k) :
    False := by
  let O := M.E.toFinset \ F
  change b + g ≤ O.card at hb
  have hd : Disjoint F O := Finset.sdiff_disjoint.symm
  obtain ⟨A, hAF, hA⟩ := Finset.exists_subset_card_eq (show a ≤ F.card by omega)
  obtain ⟨B, hBO, hB⟩ := Finset.exists_subset_card_eq (show b ≤ O.card by omega)
  obtain ⟨P, hPA, hP⟩ := Finset.exists_subset_card_eq (s := F \ A) (n := f)
    (by rw [Finset.card_sdiff_of_subset hAF, hA]; omega)
  obtain ⟨Q, hQB, hQ⟩ := Finset.exists_subset_card_eq (s := O \ B) (n := g)
    (by rw [Finset.card_sdiff_of_subset hBO, hB]; omega)
  have hPF := hPA.trans (Finset.sdiff_subset : F \ A ⊆ F)
  have hQO := hQB.trans (Finset.sdiff_subset : O \ B ⊆ O)
  have hAB := hd.mono hAF hBO
  have hPQ := hd.mono hPF hQO
  have hDis : Disjoint (A ∪ B) (P ∪ Q) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, hd.mono hAF hQO⟩,
      Finset.disjoint_union_right.mpr ⟨(hd.mono hPF hBO).symm, ?_⟩⟩
    · exact (Finset.sdiff_disjoint.mono_left hPA).symm
    · exact (Finset.sdiff_disjoint.mono_left hQB).symm
  refine binary_four_extensions_impossible v hv (A ∪ B) (P ∪ Q) hDis
    (by rw [Finset.card_union_of_disjoint hPQ, hP, hQ, hFour]) ?_
  intro x hx y hy hxy
  rw [← Finset.coe_insert, ← Finset.coe_insert, hBase]
  have hxA : x ∉ A ∪ B := fun h => Finset.disjoint_left.mp hDis h hx
  have hyA : y ∉ A ∪ B := fun h => Finset.disjoint_left.mp hDis h hy
  have hG : A ∪ B ⊆ M.E.toFinset := Finset.union_subset (hAF.trans hF)
    (hBO.trans Finset.sdiff_subset)
  have hNew : P ∪ Q ⊆ M.E.toFinset := Finset.union_subset (hPF.trans hF)
    (hQO.trans Finset.sdiff_subset)
  refine ⟨Finset.insert_subset (hNew hx) (Finset.insert_subset (hNew hy) hG), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxA]), Finset.card_insert_of_notMem hyA,
      Finset.card_union_of_disjoint hAB, hA, hB]
    omega
  · let T := insert x (insert y (A ∪ B)) ∩ F
    have hTF (z : α) (hz : z ∈ T) : z ∈ F := (Finset.mem_inter.mp hz).2
    have hAorP {z : α} (hz : z ∈ T) : z ∈ A ∪ P := by
      have hFz := hTF z hz
      have hNotO : z ∉ O := fun h => Finset.disjoint_left.mp hd hFz h
      have hNewz (h : z ∈ P ∪ Q) : z ∈ A ∪ P :=
        Finset.mem_union.mpr (Or.inr ((Finset.mem_union.mp h).resolve_right (fun h => hNotO (hQO h))))
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hz
      · exact hNewz hx
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hNewz hy
      · exact Finset.mem_union.mpr (Or.inl ((Finset.mem_union.mp hz).resolve_right (fun h => hNotO (hBO h))))
    have hAorXY : T ⊆ insert x (insert y A) := by
      intro z hz
      have hFz := hTF z hz
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hz
      · exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((Finset.mem_union.mp hz).resolve_right (fun h => Finset.disjoint_left.mp hd hFz (hBO h))))
    have h₁ := Finset.card_le_card (show T ⊆ A ∪ P from fun _ => hAorP)
    rw [Finset.card_union_of_disjoint (Finset.sdiff_disjoint.mono_left hPA).symm, hA, hP] at h₁
    have h₂ := (Finset.card_le_card hAorXY).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    rw [hA] at h₂
    change T.card ≤ k
    omega

private theorem rank_lt_of_proper_flat {α : Type*} [Fintype α] {M : Matroid α}
    {F : Set α} (hF : M.IsFlat F) (hn : F ≠ M.E) : M.eRk F < M.eRank := by
  refine lt_of_le_of_ne (M.eRk_le_eRank F) fun h => hn ?_
  simpa only [hF.closure, M.closure_ground] using
    (M.isRkFinite_of_finite (Set.toFinite F)).closure_eq_closure_of_subset_of_eRk_ge_eRk
      hF.subset_ground (by rw [M.eRk_ground, h])

private theorem graphicCore_bases_of_cyclicFlats {α : Type*} [Fintype α] (M : Matroid α)
    (F : Finset α) (hClass : ∀ G, matroidIsCyclicFlat M G → G = ∅ ∨ G = M.E ∨ G = (F : Set α)) :
    ∀ B : Finset α, M.IsBase (B : Set α) ↔ B ⊆ M.E.toFinset ∧ B.card = M.eRank.toNat ∧
      (B ∩ F).card ≤ matroidFinsetRank M F := by
  intro B
  have hRank : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
  have hFin : M.eRk (F : Set α) ≠ ⊤ := (M.isRkFinite_of_finite F.finite_toSet).eRk_lt_top.ne
  constructor
  · intro h
    have hI := h.indep.subset (Set.inter_subset_left : (B : Set α) ∩ F ⊆ B)
    refine ⟨by simpa using h.subset_ground, by simpa using congrArg ENat.toNat h.encard_eq_eRank, ?_⟩
    have he := hI.isBasis_self.encard_eq_eRk.trans_le (M.eRk_mono Set.inter_subset_right)
    rw [← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard] at he
    simpa [matroidFinsetRank] using ENat.toNat_le_toNat he hFin
  · rintro ⟨hB, hCard, hCap⟩
    have hSub : (B : Set α) ⊆ M.E := by simpa using hB
    have he : (B : Set α).encard = M.eRank := by
      rw [← ENat.natCast_toNat hRank, Set.encard_coe_eq_coe_finsetCard, hCard]
    have hI := (indep_iff_cyclicFlat_encard hSub).mpr fun G hG => by
      rcases hClass G hG with rfl | rfl | rfl
      · simp
      · simpa only [Set.inter_eq_self_of_subset_left hSub, M.eRk_ground] using he.le
      · rw [← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard, ← ENat.natCast_toNat hFin]
        exact_mod_cast hCap
    exact hI.isBase_of_eRk_ge B.finite_toSet (he.symm.trans hI.isBasis_self.encard_eq_eRk).le

/-- The nonempty reduced core has the rank-one capacity description of a
minimal matroid, with the size of the constrained set fixed by rank and size. -/
theorem graphicSchubert_reducedCore_minimal_bases {α : Type*} [Fintype α]
    (M : Matroid α) (hgraphic : IsGraphicMatroid M) (hschubert : IsSchubertMatroid M)
    (hne : (matroidReducedCore M).E.Nonempty) :
    ∃ F : Finset α, F ⊆ (matroidReducedCore M).E.toFinset ∧
      F.card = (matroidReducedCore M).E.toFinset.card - (matroidReducedCore M).eRank.toNat ∧
      ∀ B : Finset α, (matroidReducedCore M).IsBase (B : Set α) ↔
        B ⊆ (matroidReducedCore M).E.toFinset ∧ B.card = (matroidReducedCore M).eRank.toNat ∧
          (B ∩ F).card ≤ 1 := by
  let P := matroidReducedCore M
  let E := P.E.toFinset
  let r := P.eRank.toNat
  have hRank : P.eRank ≠ ⊤ := (P.eRank_ne_top_iff).mpr inferInstance
  have hNonloop {x : α} (hx : x ∈ P.E) := matroidReducedCore_isNonloop M hx
  have hCyclic := matroidReducedCore_cyclic_ground M
  have hOne := hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert M hgraphic hschubert
  have hColoop {x : α} (hx : x ∈ P.E) : ¬ P.IsColoop x := by
    intro h
    obtain ⟨C, _, hC, hxC⟩ := hCyclic x hx
    exact h.notMem_isCircuit hC hxC
  have hr : 0 < r := by
    obtain ⟨x, hx⟩ := hne
    have h := matroidFinsetRank_le_rank P {x}
    rw [matroidFinsetRank_singleton_of_isNonloop P x (hNonloop hx)] at h
    exact h
  have hlt : r < E.card := by
    obtain ⟨x, hx⟩ := hne
    by_contra hn
    apply hColoop hx
    refine Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB => ?_
    have hCard : B.ncard = r := by rw [Set.ncard_def, hB.encard_eq_eRank]
    have he : B = P.E := Set.eq_of_subset_of_ncard_le hB.subset_ground (by
      rw [Set.ncard_eq_toFinset_card', hCard]
      exact not_lt.mp hn)
    exact he.symm ▸ hx
  obtain ⟨V, ends, h⟩ := hgraphic
  let v (a : α) : V → ZMod 2 := Pi.single (ends a).1 1 + Pi.single (ends a).2 1
  have hv : ∀ X ⊆ P.E, P.Indep X ↔ LinearIndepOn (ZMod 2) v X := by
    intro X hx
    change X ⊆ (matroidReducedCore M).E at hx
    change (matroidReducedCore M).Indep X ↔ _
    rw [matroidReducedCore_eq_ground_restrict] at hx ⊢
    change X ⊆ (M.E \ M.loops) \ M.coloops at hx
    rw [Matroid.restrict_indep_iff, and_iff_left hx]
    exact h X (hx.trans (Set.sdiff_subset.trans Set.sdiff_subset))
  by_cases hf : ∃ Z, matroidIsCyclicFlat P Z ∧ Z ≠ ∅ ∧ Z ≠ P.E
  · obtain ⟨Z, hZ, h0, hE⟩ := hf
    let F := Z.toFinset
    let O := E \ F
    let k := matroidFinsetRank P F
    have hF : F ⊆ E := Set.toFinset_subset_toFinset.mpr hZ.1.subset_ground
    have hZRank : k = (P.eRk Z).toNat := by
      change matroidFinsetRank P F = _
      rw [matroidFinsetRank, Set.coe_toFinset]
    have hFinite : P.eRk Z ≠ ⊤ := (P.isRkFinite_of_finite (Set.toFinite Z)).eRk_lt_top.ne
    have hk : k < r := by
      rw [hZRank]
      have h := rank_lt_of_proper_flat hZ.1 hE
      rw [← ENat.natCast_toNat hFinite, ← ENat.natCast_toNat hRank] at h
      exact_mod_cast h
    have hk0 : 0 < k := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h0
      have h := (hNonloop (hZ.1.subset_ground hx)).eRk_eq
      have hu := ENat.toNat_le_toNat (P.eRk_mono (Set.singleton_subset_iff.mpr hx)) hFinite
      rw [h, ENat.toNat_one] at hu
      exact hZRank.symm ▸ hu
    have hkF : k < F.card := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h0
      obtain ⟨C, hCZ, hC, _⟩ := hZ.2 x hx
      have hlt' := P.eRk_lt_encard_of_dep_of_finite (Set.toFinite Z)
        (hC.dep.superset hCZ hZ.1.subset_ground)
      change k < Z.toFinset.card
      rw [hZRank, ← Set.ncard_eq_toFinset_card', Set.ncard_def]
      rw [← ENat.natCast_toNat hFinite,
        ← ENat.natCast_toNat (Set.toFinite Z).encard_lt_top.ne] at hlt'
      exact_mod_cast hlt'
    have hBase := graphicCore_bases_of_cyclicFlats P F (by
      intro G hG
      by_cases hG0 : G = ∅
      · exact Or.inl hG0
      by_cases hGE : G = P.E
      · exact Or.inr (Or.inl hGE)
      · exact Or.inr (Or.inr (by simpa [F] using hOne ⟨hG, hG0, hGE⟩ ⟨hZ, h0, hE⟩)))
    have hOut : r < k + O.card := by
      obtain ⟨x, hxE, hxZ⟩ := Set.not_subset.mp
        (fun h => hE (Set.Subset.antisymm hZ.1.subset_ground h))
      have hxO : x ∈ O := by simp [O, E, F, hxE, hxZ]
      have hx := hColoop hxE
      rw [Matroid.isColoop_iff_forall_mem_isBase] at hx
      push Not at hx
      obtain ⟨B, hB, hxB⟩ := hx
      -- A basis omitting a point outside the constraint uses strictly fewer of those points.
      have hBuf := (hBase B.toFinset).mp (by simpa using hB)
      have hd : B.toFinset \ F ⊂ O := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨(fun _ hx => Finset.mem_sdiff.mpr ⟨hBuf.1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩), fun he => ?_⟩
        exact hxB (Set.mem_toFinset.mp ((Finset.mem_sdiff.mp (he.symm ▸ hxO)).1))
      have hc := Finset.card_lt_card hd
      have hs := Finset.card_sdiff_add_card_inter B.toFinset F
      omega
    have hK : k = 1 := by
      by_contra hn
      have := binary_capacity_obstruction v hv F hF k hBase (k - 2) (r - k) 3 1
        (by omega) (by change r - k + 1 ≤ O.card; omega) (by omega) (by decide) (by omega)
      exact this
    have hO : O.card = r := by
      by_contra hn
      have := binary_capacity_obstruction v hv F hF k hBase 0 (r - 2) 1 3
        (by omega) (by change r - 2 + 3 ≤ O.card; omega) (by omega) (by decide) (by omega)
      exact this
    have hSizes : O.card = E.card - F.card := Finset.card_sdiff_of_subset hF
    change ∃ F, F ⊆ E ∧ F.card = E.card - r ∧ _
    have he : F.card = E.card - r := by omega
    change matroidFinsetRank P F = 1 at hK
    exact ⟨F, hF, he, by simpa only [hK] using hBase⟩
  · have hClass : ∀ G, matroidIsCyclicFlat P G → G = ∅ ∨ G = P.E := by
      intro G hG
      by_cases h0 : G = ∅
      · exact Or.inl h0
      · exact Or.inr (by by_contra he; exact hf ⟨G, hG, h0, he⟩)
    have hBase := graphicCore_bases_of_cyclicFlats P ∅
      (fun G hG => (hClass G hG).elim Or.inl (fun h => Or.inr (Or.inl h)))
    have hEither : r = 1 ∨ E.card - r = 1 := by
      by_contra hn
      push Not at hn
      apply binary_capacity_obstruction v hv ∅ (Finset.empty_subset _) 0
        (by simpa [matroidFinsetRank] using hBase) 0 (r - 2) 0 4
      · simp
      · change r - 2 + 4 ≤ (E \ ∅).card
        simp
        omega
      · omega
      · decide
      · decide
    obtain ⟨F, hF, hc⟩ := Finset.exists_subset_card_eq (Nat.sub_le E.card r)
    refine ⟨F, hF, hc, fun B => ?_⟩
    rw [hBase]
    simp only [Finset.inter_empty, Finset.card_empty, zero_le, and_true]
    refine ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rcases hEither with hr' | hc'
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (h.2.trans_le hr'.le)
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (hc.trans_le hc'.le)

private theorem graphicCore_bases_set {α : Type*} [Fintype α] {M : Matroid α} {F : Finset α}
    (hB : ∀ B : Finset α, M.IsBase (B : Set α) ↔
      B ⊆ M.E.toFinset ∧ B.card = M.eRank.toNat ∧ (B ∩ F).card ≤ 1) (B : Set α) :
    M.IsBase B ↔ B ⊆ M.E ∧ B.encard = M.eRank ∧ (B ∩ (F : Set α)).encard ≤ 1 := by
  have he : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
  rw [← Set.coe_toFinset B, hB, Set.encard_coe_eq_coe_finsetCard, ← ENat.natCast_toNat he,
    ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard]
  simp [Set.coe_toFinset]

private noncomputable def graphicCoreIso {α : Type*} [Fintype α] (M N : Matroid α)
    (hMg : IsGraphicMatroid M) (hMs : IsSchubertMatroid M)
    (hNg : IsGraphicMatroid N) (hNs : IsSchubertMatroid N)
    (hSize : (matroidReducedCore M).E.ncard = (matroidReducedCore N).E.ncard)
    (hRank : (matroidReducedCore M).eRank.toNat = (matroidReducedCore N).eRank.toNat) :
    MatroidGroundIso (matroidReducedCore M) (matroidReducedCore N) := by
  classical
  let P := matroidReducedCore M
  let Q := matroidReducedCore N
  by_cases hn : P.E.Nonempty
  · have hn' : Q.E.Nonempty := (Set.ncard_pos (s := Q.E)).mp
      (hSize ▸ (Set.ncard_pos (s := P.E)).mpr hn)
    let hFc := graphicSchubert_reducedCore_minimal_bases M hMg hMs hn
    let hGc := graphicSchubert_reducedCore_minimal_bases N hNg hNs hn'
    let F := Classical.choose hFc
    let G := Classical.choose hGc
    have hF := (Classical.choose_spec hFc).1
    have hnF := (Classical.choose_spec hFc).2.1
    have hFB := (Classical.choose_spec hFc).2.2
    have hG := (Classical.choose_spec hGc).1
    have hnG := (Classical.choose_spec hGc).2.1
    have hGB := (Classical.choose_spec hGc).2.2
    let A : Set P.E := Subtype.val ⁻¹' (F : Set α)
    let B : Set Q.E := Subtype.val ⁻¹' (G : Set α)
    have hcard {S : Set α} (T : Finset α) (hT : (T : Set α) ⊆ S) :
        (Subtype.val ⁻¹' (T : Set α) : Set S).ncard = T.card := by
      rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, Set.image_preimage_eq_iff.mpr]
      · simp
      · simpa using hT
    change F ⊆ P.E.toFinset at hF
    change G ⊆ Q.E.toFinset at hG
    change F.card = P.E.toFinset.card - P.eRank.toNat at hnF
    change G.card = Q.E.toFinset.card - Q.eRank.toNat at hnG
    have hAB : A.ncard = B.ncard := by
      rw [hcard F (by simpa using hF), hcard G (by simpa using hG), hnF, hnG,
        ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card', hSize, hRank]
    have hCompl : (Aᶜ : Set P.E).ncard = (Bᶜ : Set Q.E).ncard := by
      rw [Set.ncard_compl, Set.ncard_compl, Nat.card_coe_set_eq, Nat.card_coe_set_eq, hSize, hAB]
    let eA : A ≃ B := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Nat.card_coe_set_eq, hAB])
    let eC : (Aᶜ : Set P.E) ≃ (Bᶜ : Set Q.E) := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Nat.card_coe_set_eq, hCompl])
    let e := (Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr eA eC).trans (Equiv.Set.sumCompl B))
    have hMem (x : P.E) : e x ∈ B ↔ x ∈ A := by
      by_cases hx : x ∈ A
      · simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hx, hx]
      · have hh : (eC ⟨x, hx⟩).val ∉ B := (eC ⟨x, hx⟩).prop
        simpa [e, Equiv.Set.sumCompl_symm_apply_of_notMem hx, hx] using hh
    have hRank' : P.eRank = Q.eRank := by
      rw [← ENat.natCast_toNat ((P.eRank_ne_top_iff).mpr inferInstance),
        ← ENat.natCast_toNat ((Q.eRank_ne_top_iff).mpr inferInstance), hRank]
    refine MatroidGroundIso.ofIndepEquiv P Q e fun I => ?_
    have hInt : (e '' I) ∩ B = e '' (I ∩ A) := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      simp [hMem x]
    have hPre (S : Set P.E) : Subtype.val '' S ∩ (F : Set α) = Subtype.val '' (S ∩ A) := by
      rw [← Set.image_inter_preimage]
    have hPre' (S : Set Q.E) : Subtype.val '' S ∩ (G : Set α) = Subtype.val '' (S ∩ B) := by
      rw [← Set.image_inter_preimage]
    have hPI : Subtype.val '' I ⊆ P.E := by
      rintro _ ⟨x, _, rfl⟩
      exact x.prop
    have hQI : Subtype.val '' (e '' I) ⊆ Q.E := by
      rintro _ ⟨x, _, rfl⟩
      exact x.prop
    rw [Matroid.restrictSubtype_indep_iff, Matroid.restrictSubtype_indep_iff,
      matroid_indep_iff_of_singleBaseConstraint P (F : Set α) 1 (graphicCore_bases_set hFB),
      matroid_indep_iff_of_singleBaseConstraint Q (G : Set α) 1 (graphicCore_bases_set hGB),
      and_iff_right hPI, and_iff_right hQI,
      hPre, hPre', hInt, hRank']
    simp only [Subtype.coe_injective.encard_image, e.injective.encard_image]
  · have hP : P = Matroid.emptyOn α :=
      Matroid.ground_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hn)
    have hQ : Q = Matroid.emptyOn α := Matroid.ground_eq_empty_iff.mp ((Set.ncard_eq_zero (s := Q.E)).mp
      (hSize ▸ ((Set.ncard_eq_zero (s := P.E)).mpr (Set.not_nonempty_iff_eq_empty.mp hn))))
    change MatroidGroundIso P Q
    rw [hP, hQ]
    exact MatroidGroundIso.refl _

private theorem graphicCore_coeff_x {α : Type*} [Fintype α] (M : Matroid α)
    (hg : IsGraphicMatroid M) (hs : IsSchubertMatroid M) (hn : (matroidReducedCore M).E.Nonempty) :
    (matroidTuttePolynomial (matroidReducedCore M)).coeff (Finsupp.single false 1) ≠ 0 := by
  let P := matroidReducedCore M
  let r := P.eRank.toNat
  obtain ⟨F, hF, hcard, hB⟩ := graphicSchubert_reducedCore_minimal_bases M hg hs hn
  change F ⊆ P.E.toFinset at hF
  let O := P.E.toFinset \ F
  change F.card = P.E.toFinset.card - r at hcard
  have hRank : r ≤ P.E.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_def]
    exact ENat.toNat_le_toNat P.eRank_le_encard_ground (Set.toFinite P.E).encard_lt_top.ne
  have hr : 0 < r := by
    obtain ⟨x, hx⟩ := hn
    have hd := matroidFinsetRank_le_rank P {x}
    rw [matroidFinsetRank_singleton_of_isNonloop P x (matroidReducedCore_isNonloop M hx)] at hd
    exact hd
  have hO : O.card = r := by
    rw [Finset.card_sdiff_of_subset hF, hcard]
    omega
  have hOs : O ⊆ P.E.toFinset := Finset.sdiff_subset
  have hOI : O ∩ F = ∅ := Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint
  have hBase := (hB O).mpr ⟨hOs, hO, by simp [hOI]⟩
  have hFne : F.Nonempty := by
    by_contra hf
    have h := Finset.not_nonempty_iff_eq_empty.mp hf
    have he : O = P.E.toFinset := by simp [O, h]
    obtain ⟨x, hx⟩ := hn
    have hxO : x ∈ (O : Set α) := by simpa [he] using hx
    obtain ⟨C, hC, hCirc, _⟩ := matroidReducedCore_cyclic_ground M x hx
    have hOC : C ⊆ (O : Set α) := by simpa [he] using hC
    exact hCirc.not_indep (hBase.indep.subset hOC)
  obtain ⟨x, hx⟩ := hFne
  let T := insert x O
  have hxO : x ∉ O := fun h => (Finset.mem_sdiff.mp h).2 hx
  have hT : T ⊆ P.E.toFinset := Finset.insert_subset (hF hx) hOs
  have hTCard : T.card = r + 1 := by rw [Finset.card_insert_of_notMem hxO, hO]
  have hSp : P.Spanning (T : Set α) := hBase.spanning.superset
    (Finset.coe_subset.mpr (Finset.subset_insert _ _)) (by simpa using hT)
  have he : P ↾ (T : Set α) = finiteUniformMatroid r (T : Set α) := by
    refine Matroid.ext_isBase rfl fun B hBT => ?_
    change B ⊆ (T : Set α) at hBT
    rw [hSp.isBase_restrict_iff, finiteUniformMatroid_isBase_iff _ _ _ (by
      rw [Set.ncard_coe_finset, hTCard]; omega)]
    rw [graphicCore_bases_set hB]
    have hGround : B ⊆ P.E := hBT.trans (by simpa using hT)
    have hCap : (B ∩ (F : Set α)).encard ≤ 1 := by
      have hSub : B ∩ (F : Set α) ⊆ ({x} : Set α) := by
        intro y hy
        rcases (Finset.mem_insert.mp (hBT hy.1)) with rfl | ho
        · exact Set.mem_singleton _
        · exact ((Finset.mem_sdiff.mp ho).2 hy.2).elim
      simpa using Set.encard_mono hSub
    have hRank' : P.eRank = (r : ℕ∞) :=
      (ENat.natCast_toNat ((P.eRank_ne_top_iff).mpr inferInstance)).symm
    change (B ⊆ P.E ∧ B.encard = P.eRank ∧ (B ∩ (F : Set α)).encard ≤ 1) ∧
      B ⊆ (T : Set α) ↔ B ⊆ (T : Set α) ∧ B.ncard = r
    rw [and_iff_left hBT, and_iff_right hBT, and_iff_left hCap, and_iff_right hGround,
      hRank', ← Set.Finite.cast_ncard_eq (Set.toFinite B)]
    exact_mod_cast Iff.rfl
  have hMono := matroidTuttePolynomial_coeff_restrict_le_of_base P (T : Set α) (O : Set α)
    (by simpa using hT) hBase (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    (fun _ hx => matroidReducedCore_isNonloop M hx) (Finsupp.single false 1)
  rw [he] at hMono
  exact ((finiteUniformMatroid_coeff_x_pos (T : Set α) r hr
    (Or.inl (by simp [hTCard]))).trans_le hMono).ne'

/-- The ordinary Tutte polynomial is valuatively universal over the
rationals on graphic Schubert matroids of fixed rank and ground. -/
theorem matroidGraphicSchubert_tutte_universal {α : Type*} [Fintype α] (r : ℕ)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      IsGraphicMatroid M → IsSchubertMatroid M → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M := by
  suffices h : ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      (IsGraphicMatroid M ∧ IsSchubertMatroid M) → M.E = Set.univ → M.eRank.toNat = r →
      L (matroidTuttePolynomialRat M) = f M by
    obtain ⟨L, hL⟩ := h
    exact ⟨L, fun M hg hs hE hr => hL M ⟨hg, hs⟩ hE hr⟩
  refine matroidTutte_universal_on_of_integer_GInvariant_relations r
    (fun M => IsGraphicMatroid M ∧ IsSchubertMatroid M) ?_ f hval hinv
  intro ι s w M hC hE hr hT p
  refine matroidGInvariant_sum_eq_zero_of_reducedCoreTutteKey s w M
    (fun i hi => graphicCore_coeff_x _ (hC i hi).1 (hC i hi).2) ?_ hT p
  intro i j hi hj hek
  have hS : (M i).E.ncard = (M j).E.ncard := by rw [hE i hi, hE j hj]
  have hR : (M i).eRank.toNat = (M j).eRank.toNat := (hr i hi).trans (hr j hj).symm
  have hl := congrArg Prod.fst hek
  change (M i).loops.toFinset.card = (M j).loops.toFinset.card at hl
  have hN : (matroidReducedCore (M i)).E.Nonempty ↔ (matroidReducedCore (M j)).E.Nonempty := by
    rw [reducedCore_nonempty_iff, reducedCore_nonempty_iff, hl, hR, hE i hi, hE j hj]
  have hc := congrArg Prod.snd hek
  change _ + (if (matroidReducedCore (M i)).E.Nonempty then 1 else 0) =
    _ + (if (matroidReducedCore (M j)).E.Nonempty then 1 else 0) at hc
  rw [hN] at hc
  have hC' : (M i).coloops.ncard = (M j).coloops.ncard := by
    simpa [Set.ncard_eq_toFinset_card'] using Nat.add_right_cancel hc
  have hL : (M i).loops.ncard = (M j).loops.ncard := by simpa [Set.ncard_eq_toFinset_card'] using hl
  have e := graphicCoreIso (M i) (M j) (hC i hi).1 (hC i hi).2 (hC j hj).1 (hC j hj).2
    (by rw [matroidReducedCore_ground_card, matroidReducedCore_ground_card, hS, hL, hC'])
    (by rw [matroidReducedCore_rank, matroidReducedCore_rank, hR, hC'])
  have hL' : (M i).loops.encard = (M j).loops.encard := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite (M i).loops),
      ← Set.Finite.cast_ncard_eq (Set.toFinite (M j).loops), hL]
  have hS' : (M i).E.encard = (M j).E.encard := by rw [hE i hi, hE j hj]
  have hG := (liftReducedCoreConfiguration (M i) (M j) hL' hS' e.cyclicFlatConfigIso).finiteMatroidGInvariant_eq
  simpa only [finiteMatroidGInvariant_eq_ambient] using hG

/-- Ordinary Tutte sufficiency for graphic Schubert matroids. -/
theorem matroidGraphicSchubert_invariants_eq_of_tutte_eq {α β : Type} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β)
    (hMg : IsGraphicMatroid M) (hMs : IsSchubertMatroid M)
    (hNg : IsGraphicMatroid N) (hNs : IsSchubertMatroid N)
    (hT : matroidTuttePolynomial M = matroidTuttePolynomial N) :
    finiteMatroidNullityOneProfile M = finiteMatroidNullityOneProfile N ∧
      finiteMatroidCircuitPolynomial M = finiteMatroidCircuitPolynomial N ∧
      finiteMatroidSphereCount M = finiteMatroidSphereCount N :=
  matroidOneProperCyclicFlatCore_invariants_eq_of_tutte_eq M N
    (hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert M hMg hMs)
    (hasAtMostOneProperCyclicFlat_reducedCore_of_graphic_schubert N hNg hNs) hT

end DaisyRips
