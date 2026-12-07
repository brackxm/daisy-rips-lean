/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PuncturedSphere

open ContinuousMap

namespace DaisyRips

/-- A nullhomotopy to `p` which fixes the entire original inverse image of `p`.
This support control allows target-wedge gluing without activating two axes. -/
structure FixedPointNullhomotopy {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A,X)) (p : X) where
  homotopy : Homotopy f (ContinuousMap.const A p)
  fixed : ∀ t a, f a = p → homotopy (t,a) = p

theorem FixedPointNullhomotopy.toNullhomotopic
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {f : C(A,X)} {p : X} (H : FixedPointNullhomotopy f p) : f.Nullhomotopic :=
  ⟨p,⟨H.homotopy⟩⟩

/-- Compose a basepoint-stationary approximation homotopy with a strong
nullhomotopy of its endpoint. -/
noncomputable def fixedPointNullhomotopy_prepend
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {f g : C(A,X)} (p : X) (H : Homotopy f g)
    (hH : ∀ t x,f x=p → H (t,x)=p) (K : FixedPointNullhomotopy g p) :
    FixedPointNullhomotopy f p := by
  refine ⟨H.trans K.homotopy,?_⟩
  intro t x hx
  have hg : g x=p := (H.map_one_left x).symm.trans (hH 1 x hx)
  exact homotopy_trans_fixed H K.homotopy x p
    (fun s=>hH s x hx) (fun s=>K.fixed s x hg) t

/-- Actual omitted-point contraction, including stationarity on the entire
basepoint inverse image. -/
noncomputable def sphereMap_fixedNullhomotopy_of_omitted
    {A : Type*} [TopologicalSpace A] (d : ℕ)
    (f : C(A,EuclideanSphereModel d)) (a p : EuclideanSphereModel d)
    (hp : p≠a) (hf : ∀ x,f x≠a) : FixedPointNullhomotopy f p := by
  let f' : C(A,PuncturedSphere d a) := ⟨fun x=>⟨f x,hf x⟩,f.continuous.subtype_mk _⟩
  let i : C(PuncturedSphere d a,EuclideanSphereModel d) := ⟨Subtype.val,continuous_subtype_val⟩
  let H := (Homotopy.refl i).comp ((puncturedSphereContraction d a p hp).compContinuousMap f')
  refine ⟨H,?_⟩
  intro t x hx
  change ((puncturedSphereContraction d a p hp) (t,f' x)).1=p
  have heq : f' x=(⟨p,hp⟩ : PuncturedSphere d a) := Subtype.ext hx
  rw [heq,puncturedSphereContraction_point]

/-- The actual axes model projects a compact pointed wedge onto either summand. -/
noncomputable def pointedWedgeProjectionLeft
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (p : X) (q : Y) :
    C(PointedWedge p q,X) :=
  ⟨fun z => (pointedWedgeAxesHomeomorph p q z).1.1,by fun_prop⟩

noncomputable def pointedWedgeProjectionRight
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (p : X) (q : Y) :
    C(PointedWedge p q,Y) :=
  ⟨fun z => (pointedWedgeAxesHomeomorph p q z).1.2,by fun_prop⟩

@[simp] theorem pointedWedgeProjectionLeft_point
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (p : X) (q : Y) :
    pointedWedgeProjectionLeft p q (pointedWedgePoint p q)=p := rfl

@[simp] theorem pointedWedgeProjectionRight_point
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (p : X) (q : Y) :
    pointedWedgeProjectionRight p q (pointedWedgePoint p q)=q := rfl

private noncomputable def pointedWedgeHomotopyOfProjections
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (f g : C(A, PointedWedge p q))
    (H : Homotopy ((pointedWedgeProjectionLeft p q).comp f) ((pointedWedgeProjectionLeft p q).comp g))
    (K : Homotopy ((pointedWedgeProjectionRight p q).comp f) ((pointedWedgeProjectionRight p q).comp g))
    (haxis : ∀ z, H z = p ∨ K z = q) : Homotopy f g := by
  let e := pointedWedgeAxesHomeomorph p q
  let D : C(unitInterval × A, {z : X × Y // z.1 = p ∨ z.2 = q}) :=
    ⟨fun z => ⟨(H z, K z), haxis z⟩, (H.continuous.prodMk K.continuous).subtype_mk haxis⟩
  refine ⟨⟨fun z => e.symm (D z), e.symm.continuous.comp D.continuous⟩, ?_, ?_⟩
  · intro a
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (Prod.ext (H.map_zero_left a) (K.map_zero_left a))
  · intro a
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (Prod.ext (H.map_one_left a) (K.map_one_left a))

private theorem pointedWedgeHomotopyOfProjections_apply
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (f g : C(A, PointedWedge p q))
    (H : Homotopy ((pointedWedgeProjectionLeft p q).comp f) ((pointedWedgeProjectionLeft p q).comp g))
    (K : Homotopy ((pointedWedgeProjectionRight p q).comp f) ((pointedWedgeProjectionRight p q).comp g))
    (haxis : ∀ z, H z = p ∨ K z = q) (z : unitInterval × A) :
    (pointedWedgeAxesHomeomorph p q (pointedWedgeHomotopyOfProjections p q f g H K haxis z)).val =
      (H z, K z) :=
  congrArg Subtype.val ((pointedWedgeAxesHomeomorph p q).apply_symm_apply ⟨(H z, K z), haxis z⟩)

/-- Independent strong nullhomotopies glue in the target wedge because the
original axes have disjoint non-basepoint supports. -/
noncomputable def fixedPointNullhomotopy_targetWedge
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (f : C(A, PointedWedge p q))
    (H : FixedPointNullhomotopy ((pointedWedgeProjectionLeft p q).comp f) p)
    (K : FixedPointNullhomotopy ((pointedWedgeProjectionRight p q).comp f) q) :
    FixedPointNullhomotopy f (pointedWedgePoint p q) := by
  have haxis (z : unitInterval × A) : H.homotopy z = p ∨ K.homotopy z = q := by
    rcases (pointedWedgeAxesHomeomorph p q (f z.2)).2 with hx | hy
    · exact Or.inl (H.fixed z.1 z.2 hx)
    · exact Or.inr (K.fixed z.1 z.2 hy)
  refine ⟨pointedWedgeHomotopyOfProjections p q f (ContinuousMap.const A (pointedWedgePoint p q))
    H.homotopy K.homotopy haxis, ?_⟩
  intro t a ha
  apply (pointedWedgeAxesHomeomorph p q).injective
  apply Subtype.ext
  refine (pointedWedgeHomotopyOfProjections_apply p q f
    (ContinuousMap.const A (pointedWedgePoint p q)) H.homotopy K.homotopy haxis (t, a)).trans ?_
  apply Prod.ext
  · exact H.fixed t a (by change pointedWedgeProjectionLeft p q (f a) = p; rw [ha]; rfl)
  · exact K.fixed t a (by change pointedWedgeProjectionRight p q (f a) = q; rw [ha]; rfl)

/-- To contract to a point of the left summand, first contract the right
projection, holding the left summand fixed. The symmetric construction
contracts to a point of the right summand. -/
theorem pointedWedge_fixedNullhomotopy_at
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y)
    (hX : ∀ (f : C(A, X)) (x : X), Nonempty (FixedPointNullhomotopy f x))
    (hY : ∀ (f : C(A, Y)) (y : Y), Nonempty (FixedPointNullhomotopy f y))
    (f : C(A, PointedWedge p q)) (z : PointedWedge p q) :
    Nonempty (FixedPointNullhomotopy f z) := by
  let l := pointedWedgeProjectionLeft p q
  let r := pointedWedgeProjectionRight p q
  refine Quot.inductionOn z ?_
  rintro (x | y)
  · change Nonempty (FixedPointNullhomotopy f (pointedWedgeLeft p q x))
    let i := pointedWedgeLeft p q
    let g := i.comp (l.comp f)
    obtain ⟨K⟩ := hY (r.comp f) q
    obtain ⟨H⟩ := hX (l.comp f) x
    have haxis (w : unitInterval × A) : l (f w.2) = p ∨ K.homotopy w = q := by
      rcases (pointedWedgeAxesHomeomorph p q (f w.2)).2 with hl | hr
      · exact Or.inl hl
      · exact Or.inr (K.fixed w.1 w.2 hr)
    let L := pointedWedgeHomotopyOfProjections p q f g (Homotopy.refl (l.comp f)) K.homotopy haxis
    have hf (t : unitInterval) (a : A) (ha : f a = i x) : L (t, a) = i x := by
      apply (pointedWedgeAxesHomeomorph p q).injective
      apply Subtype.ext
      change (pointedWedgeAxesHomeomorph p q (L (t, a))).val = (x, q)
      exact (pointedWedgeHomotopyOfProjections_apply p q f g
        (Homotopy.refl (l.comp f)) K.homotopy haxis (t, a)).trans
        (Prod.ext (congrArg l ha) (K.fixed t a (congrArg r ha)))
    let H' : FixedPointNullhomotopy g (i x) :=
      ⟨(Homotopy.refl i).comp H.homotopy,
        fun t a ha => congrArg i (H.fixed t a (congrArg l ha))⟩
    exact ⟨fixedPointNullhomotopy_prepend (i x) L hf H'⟩
  · change Nonempty (FixedPointNullhomotopy f (pointedWedgeRight p q y))
    let i := pointedWedgeRight p q
    let g := i.comp (r.comp f)
    obtain ⟨H⟩ := hX (l.comp f) p
    obtain ⟨K⟩ := hY (r.comp f) y
    have haxis (w : unitInterval × A) : H.homotopy w = p ∨ r (f w.2) = q := by
      rcases (pointedWedgeAxesHomeomorph p q (f w.2)).2 with hl | hr
      · exact Or.inl (H.fixed w.1 w.2 hl)
      · exact Or.inr hr
    let L := pointedWedgeHomotopyOfProjections p q f g H.homotopy (Homotopy.refl (r.comp f)) haxis
    have hf (t : unitInterval) (a : A) (ha : f a = i y) : L (t, a) = i y := by
      apply (pointedWedgeAxesHomeomorph p q).injective
      apply Subtype.ext
      change (pointedWedgeAxesHomeomorph p q (L (t, a))).val = (p, y)
      exact (pointedWedgeHomotopyOfProjections_apply p q f g
        H.homotopy (Homotopy.refl (r.comp f)) haxis (t, a)).trans
        (Prod.ext (H.fixed t a (congrArg l ha)) (congrArg r ha))
    let K' : FixedPointNullhomotopy g (i y) :=
      ⟨(Homotopy.refl i).comp K.homotopy,
        fun t a ha => congrArg i (K.fixed t a (congrArg r ha))⟩
    exact ⟨fixedPointNullhomotopy_prepend (i y) L hf K'⟩

/-- Stationary summand nullhomotopies glue on the source wedge. -/
noncomputable def fixedPointNullhomotopy_sourceWedge
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X) (q : Y) (r : Z) (f : C(PointedWedge p q,Z))
    (hf : f (pointedWedgePoint p q)=r)
    (H : FixedPointNullhomotopy (f.comp (pointedWedgeLeft p q)) r)
    (K : FixedPointNullhomotopy (f.comp (pointedWedgeRight p q)) r) :
    FixedPointNullhomotopy f r := by
  let D := attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
    H.homotopy.toContinuousMap K.homotopy.toContinuousMap (by
      intro t u
      cases u
      exact (H.fixed t p hf).trans (K.fixed t q (by
        change f (pointedWedgeRight p q q)=r
        rw [← pointedWedge_glue p q]
        exact hf)).symm)
  refine ⟨⟨D,?_,?_⟩,?_⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact H.homotopy.map_zero_left x
    | inr y => exact K.homotopy.map_zero_left y
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact H.homotopy.map_one_left x
    | inr y => exact K.homotopy.map_one_left y
  · intro t z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl x => exact H.fixed t x
    | inr y => exact K.fixed t y

/-- A fixed-point nullhomotopy theorem for maps from a given source into
one sphere extends to maps from that source into every finite bouquet. -/
theorem sphereBouquet_target_fixedNullhomotopy {A : Type*} [TopologicalSpace A] (d : ℕ)
    (hSphere : ∀ f : C(A,EuclideanSphereModel d),
      Nonempty (FixedPointNullhomotopy f (euclideanSphereBasepoint d))) (n : ℕ)
    (f : C(A,SphereBouquet d n)) :
    Nonempty (FixedPointNullhomotopy f (sphereBouquetBasepoint d n)) := by
  induction n with
  | zero =>
    refine ⟨⟨⟨⟨fun _=>(),continuous_const⟩,?_,?_⟩,?_⟩⟩
    · intro x;exact Subsingleton.elim _ _
    · intro x;rfl
    · intro t x hx;rfl
  | succ n ih =>
    let p := sphereBouquetBasepoint d n
    let q := euclideanSphereBasepoint d
    change C(A,PointedWedge p q) at f
    obtain ⟨H⟩ := ih ((pointedWedgeProjectionLeft p q).comp f)
    obtain ⟨K⟩ := hSphere ((pointedWedgeProjectionRight p q).comp f)
    exact ⟨fixedPointNullhomotopy_targetWedge p q f H K⟩

/-- Arbitrary fixed endpoints in the sphere summands also give arbitrary
fixed endpoints in the finite bouquet. -/
theorem sphereBouquet_target_fixedNullhomotopy_at {A : Type*} [TopologicalSpace A] (d : ℕ)
    (hSphere : ∀ (f : C(A, EuclideanSphereModel d)) (p : EuclideanSphereModel d),
      Nonempty (FixedPointNullhomotopy f p)) (n : ℕ)
    (f : C(A, SphereBouquet d n)) (p : SphereBouquet d n) :
    Nonempty (FixedPointNullhomotopy f p) := by
  induction n with
  | zero =>
    have he : f = ContinuousMap.const A p := by
      ext x
      exact Subsingleton.elim _ _
    subst f
    exact ⟨⟨Homotopy.refl _, fun _ _ _ => rfl⟩⟩
  | succ n ih =>
    exact pointedWedge_fixedNullhomotopy_at (sphereBouquetBasepoint d n)
      (euclideanSphereBasepoint d) ih hSphere f p

/-- After the sphere-to-target result is proved, finite source bouquets glue at
their actual chosen point, including the zero-copy convention. -/
theorem sphereBouquet_source_fixedNullhomotopy
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] (p : Y)
    (hSphere : ∀ f : C(EuclideanSphereModel d,Y),Nonempty (FixedPointNullhomotopy f p))
    (n : ℕ) (f : C(SphereBouquet d n,Y)) (hf : f (sphereBouquetBasepoint d n)=p) :
    Nonempty (FixedPointNullhomotopy f p) := by
  induction n with
  | zero =>
    refine ⟨⟨⟨⟨fun _=>p,continuous_const⟩,?_,?_⟩,?_⟩⟩
    · intro x;cases x;exact hf.symm
    · intro x;rfl
    · intro t x hx;rfl
  | succ n ih =>
    let q := sphereBouquetBasepoint d n
    let r := euclideanSphereBasepoint d
    change C(PointedWedge q r,Y) at f
    obtain ⟨H⟩ := ih (f.comp (pointedWedgeLeft q r)) hf
    obtain ⟨K⟩ := hSphere (f.comp (pointedWedgeRight q r))
    exact ⟨fixedPointNullhomotopy_sourceWedge q r p f hf H K⟩

end DaisyRips
