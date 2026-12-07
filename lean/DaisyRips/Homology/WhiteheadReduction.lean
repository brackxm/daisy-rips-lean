/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationBoundarySphere
import DaisyRips.Homology.SphericalHurewicz
import DaisyRips.Topology.SkeletonCone
import DaisyRips.Topology.SphereBouquetConnectivity

open CategoryTheory.Limits ContinuousMap Convexity
open scoped unitInterval Topology Topology.Homotopy

namespace DaisyRips

noncomputable section

variable {X : Type} [TopologicalSpace X]

private theorem zeroSphere_finite : Finite (EuclideanSphereModel 0) := by
  let p := euclideanSphereBasepoint 0
  let q : EuclideanSphereModel 0 := ⟨-p.val, by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact norm_eq_of_mem_sphere p⟩
  let f : Bool → EuclideanSphereModel 0 := fun b => if b then p else q
  apply Finite.of_surjective f
  intro x
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_one] at h
  have hval : x.val 0 = 1 ∨ x.val 0 = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    exact h.symm
  rcases hval with h | h
  · refine ⟨true, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    exact h.symm
  · refine ⟨false, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    exact h.symm

private theorem zeroSphere_nullhomotopic [PathConnectedSpace X] (f : C(EuclideanSphereModel 0, X)) :
    f.Nullhomotopic := by
  let : Finite (EuclideanSphereModel 0) := zeroSphere_finite
  let p := f (euclideanSphereBasepoint 0)
  let P (x : EuclideanSphereModel 0) := PathConnectedSpace.somePath (f x) p
  exact ⟨p, ⟨⟨⟨fun z => P z.2 z.1,
    continuous_prod_of_discrete_right.mpr fun x => (P x).continuous⟩,
    fun x => (P x).source, fun x => (P x).target⟩⟩⟩

/-- Triviality of the cubical homotopy group at the image of the sphere
basepoint implies nullhomotopy of the sphere map. -/
theorem sphereMap_nullhomotopic_of_subsingleton {n : ℕ} (hn : 0 < n)
    (f : C(EuclideanSphereModel n, X))
    (h : Subsingleton (HomotopyGroup.Pi n X (f (euclideanSphereBasepoint n)))) :
    f.Nullhomotopic := by
  let x := f (euclideanSphereBasepoint n)
  let a := sphereMapCubeLoop f (rfl : f (euclideanSphereBasepoint n) = x)
  let c : GenLoop (Fin n) X x := GenLoop.const
  have hq : GenLoop.Homotopic a c := Quotient.exact (h.allEq (cubeLoopClass a) (cubeLoopClass c))
  obtain ⟨H⟩ := cubeLoopSphereMap_homotopicRel hn hq
  have hc : cubeLoopSphereMap hn c = ContinuousMap.const (EuclideanSphereModel n) x := by
    ext y
    obtain ⟨t, rfl⟩ := (cubeBoundarySphere_isQuotientMap n hn).surjective y
    exact cubeLoopSphereMap_apply_quotient hn c t
  exact ⟨x, ⟨H.toHomotopy.cast (cubeLoopSphereMap_sphereMapCubeLoop hn f rfl) hc⟩⟩

/-- A map from a finite simplicial realization extends over its simplicial
cone when every sphere map to the target is nullhomotopic. -/
theorem realizationMap_nullhomotopic_of_sphere_null {V : Type}
    [DecidableEq V] [Finite V] [Nonempty X] (K : AbstractSimplicialComplex V)
    (hSphere : ∀ d (f : C(EuclideanSphereModel d, X)), f.Nullhomotopic)
    (f : C(geometricRealization K, X)) : f.Nullhomotopic := by
  by_cases hv : Nonempty V
  · let : Nonempty V := hv
    let L := abstractConeComplex K
    let P (S : Finset (Option V)) := none ∉ S
    let v := Classical.arbitrary V
    let r : Option V → V := fun i => i.getD v
    have hr (S : Finset (Option V)) (h : P S) : S.image r = coneDrop S := by
      ext w
      constructor
      · intro hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        cases a with
        | none => exact (h ha).elim
        | some a => exact (mem_coneDrop S a).mpr ha
      · intro hw
        exact Finset.mem_image.mpr ⟨some w, (mem_coneDrop S w).mp hw, rfl⟩
    have hP : ∀ ⦃F T⦄, F ∈ L → P F → T ⊆ F → T.Nonempty → P T :=
      fun {_ _} _ hF hT _ hNone => hF (hT hNone)
    have hmap (z : realizationOnFaces L P) :
        (StdSimplex.map r z.val.val).weights.support ∈ K := by
      have hs := Finsupp.support_mapDomain_of_nonneg z.val.val.nonneg r
      change (StdSimplex.map r z.val.val).weights.support = z.val.val.weights.support.image r at hs
      rw [hs, hr _ z.prop]
      rcases (mem_abstractConeComplex K _).mp z.val.prop with ⟨hn, hzero | hk⟩
      · obtain ⟨a, ha⟩ := hn
        cases a with
        | none => exact (z.prop ha).elim
        | some a => exact (Finset.notMem_empty a (hzero ▸ (mem_coneDrop _ a).mpr ha)).elim
      · exact hk
    let R : C(realizationOnFaces L P, geometricRealization K) :=
      ⟨fun z => ⟨StdSimplex.map r z.val.val, hmap z⟩,
        ((StdSimplex.continuous_map ℝ r).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hmap⟩
    obtain ⟨G, hG⟩ := realizationOnFaces_extend_of_sphere_null L hSphere P hP (f.comp R)
    let i : C(geometricRealization K, geometricRealization L) :=
      realizationMap Option.some (fun S h => (abstractConeComplex_some_face_iff K S).mpr h)
    have hi (z : geometricRealization K) : P (i z).val.weights.support := by
      change none ∉ (i z).val.weights.support
      rw [realizationMap_support]
      simp
    have hbase : G.comp i = f := by
      ext z
      refine (hG ⟨i z, hi z⟩).trans (congrArg f ?_)
      apply Subtype.ext
      change (StdSimplex.map r (StdSimplex.map Option.some z.val)) = z.val
      rw [StdSimplex.map_map]
      exact StdSimplex.map_id z.val
    let apex := realizationVertex L none
    let H := (ContinuousMap.Homotopy.refl G).comp ((abstractConeRealizationContraction K).compContinuousMap i)
    refine ⟨G apex, ⟨H.cast ?_ ?_⟩⟩
    · simpa only [ContinuousMap.id_comp] using hbase
    · rfl
  · let : IsEmpty V := not_nonempty_iff.mp hv
    have : IsEmpty (geometricRealization K) := ⟨fun z => by
      obtain ⟨a, _⟩ := z.val.support_weights_nonempty
      exact isEmptyElim a⟩
    let p : X := Classical.arbitrary X
    have he : f = ContinuousMap.const (geometricRealization K) p := by
      ext z
      exact isEmptyElim z
    exact ⟨p, ⟨(ContinuousMap.Homotopy.refl _).cast rfl he⟩⟩

/-- The point case of weak Whitehead for finite simplicial realizations.
Path connectedness and vanishing positive homotopy groups give an actual
contraction by extending the identity over the cone. -/
theorem finiteRealization_contractible_of_homotopyGroups_subsingleton {V : Type}
    [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)
    [PathConnectedSpace (geometricRealization K)]
    (hπ : ∀ n : ℕ, 0 < n → ∀ x : geometricRealization K,
      Subsingleton (HomotopyGroup.Pi n (geometricRealization K) x)) :
    ContractibleSpace (geometricRealization K) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  apply realizationMap_nullhomotopic_of_sphere_null K
  intro n f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact zeroSphere_nullhomotopic f
  exact sphereMap_nullhomotopic_of_subsingleton hn f (hπ n hn _)

/-- The homological point criterion for a finite realization, reduced to
the first-positive-degree Hurewicz injectivity statement on that realization. -/
theorem finiteRealization_contractible_of_acyclic_of_hurewiczInjective {V : Type}
    [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)
    [SimplyConnectedSpace (geometricRealization K)]
    (hH : ∀ n : ℕ, 0 < n → IsZero (integralSingularHomology n (geometricRealization K)))
    (orientation : ∀ n, integralSingularHomology n (EuclideanSphereModel n))
    (hurewicz : ∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ k : ℕ, 0 < k → k < n → ∀ x : geometricRealization K,
          Subsingleton (HomotopyGroup.Pi k (geometricRealization K) x)) →
      ∀ x : geometricRealization K,
        Function.Injective (sphericalHurewicz (by omega : 0 < n) x (orientation n))) :
    ContractibleSpace (geometricRealization K) := by
  apply finiteRealization_contractible_of_homotopyGroups_subsingleton K
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x
    by_cases h : n = 1
    · subst n
      exact (HomotopyGroup.pi1EquivFundamentalGroup (x := x)).injective.subsingleton
    · have h₂ : 2 ≤ n := by omega
      let : Subsingleton (integralSingularHomology n (geometricRealization K)) :=
        ModuleCat.isZero_iff_subsingleton.mp (hH n hn)
      exact (hurewicz n h₂ (fun k hk hkn => ih k hkn hk) x).subsingleton

/-- Summand homotopies that follow the same path at the wedge point glue
to a homotopy of the entire finite bouquet. -/
theorem sphereBouquet_homotopy_of_summands {n b : ℕ}
    (f g : C(SphereBouquet n b, X)) (P : C(I, X))
    (h₀ : P 0 = f (sphereBouquetBasepoint n b))
    (h₁ : P 1 = g (sphereBouquetBasepoint n b))
    (h : ∀ i, ∃ H : ContinuousMap.Homotopy (f.comp (sphereBouquetSummand n b i))
      (g.comp (sphereBouquetSummand n b i)),
      ∀ t, H (t, euclideanSphereBasepoint n) = P t) :
    ∃ H : ContinuousMap.Homotopy f g, ∀ t, H (t, sphereBouquetBasepoint n b) = P t := by
  induction b with
  | zero =>
    exact ⟨⟨⟨fun z => P z.1, P.continuous.comp continuous_fst⟩,
      fun z => by cases z; exact h₀, fun z => by cases z; exact h₁⟩, fun _ => rfl⟩
  | succ b ih =>
    let p := sphereBouquetBasepoint n b
    let q := euclideanSphereBasepoint n
    let L := pointedWedgeLeft p q
    let R := pointedWedgeRight p q
    obtain ⟨H, hH⟩ := ih (f.comp L) (g.comp L) h₀ h₁ (fun i => h i.succ)
    obtain ⟨J, hJ⟩ := h 0
    let D := attachmentPushoutFamilyDesc (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
      H.toContinuousMap J.toContinuousMap (fun t _ => (hH t).trans (hJ t).symm)
    refine ⟨⟨D, ?_, ?_⟩, hH⟩
    · intro z
      refine Quot.inductionOn z fun s => ?_
      rcases s with a | a
      · exact H.map_zero_left a
      · exact J.map_zero_left a
    · intro z
      refine Quot.inductionOn z fun s => ?_
      rcases s with a | a
      · exact H.map_one_left a
      · exact J.map_one_left a

@[simp]
theorem sphereBouquetSummand_basepoint (n b : ℕ) (i : Fin b) :
    sphereBouquetSummand n b i (euclideanSphereBasepoint n) = sphereBouquetBasepoint n b := by
  induction b with
  | zero => exact i.elim0
  | succ b ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (pointedWedge_glue (sphereBouquetBasepoint n b) (euclideanSphereBasepoint n)).symm
    · exact congrArg (pointedWedgeLeft _ _) (ih j)

/-- In a path-connected target a map from a bouquet is homotopic to
one taking its wedge point to any prescribed point. -/
theorem sphereBouquet_exists_homotopic_based [PathConnectedSpace X] {n b : ℕ} (hn : 0 < n)
    (f : C(SphereBouquet n b, X)) (x : X) :
    ∃ g : C(SphereBouquet n b, X), f.Homotopic g ∧ g (sphereBouquetBasepoint n b) = x := by
  classical
  let p := sphereBouquetBasepoint n b
  let P := PathConnectedSpace.somePath (f p) x
  have hi (i : Fin b) :
      ∃ g : C(EuclideanSphereModel n, X),
        ∃ H : ContinuousMap.Homotopy (f.comp (sphereBouquetSummand n b i)) g,
          ∀ t, H (t, euclideanSphereBasepoint n) = P t := by
    let P' : Path ((f.comp (sphereBouquetSummand n b i)) (euclideanSphereBasepoint n)) x :=
      P.cast (congrArg f (sphereBouquetSummand_basepoint n b i)) rfl
    exact sphereMap_homotopy_along_basepoint_path hn _ P'
  choose f' H hH using hi
  have hf' (i : Fin b) : f' i (euclideanSphereBasepoint n) = x :=
    (H i).map_one_left _ |>.symm.trans ((hH i 1).trans P.target)
  obtain ⟨g, hg, hgi⟩ := sphereBouquet_exists_map_of_sphereMaps b f' hf'
  obtain ⟨J, _⟩ := sphereBouquet_homotopy_of_summands f g P.toContinuousMap P.source
    (P.target.trans hg.symm) fun i => ⟨(H i).cast rfl (hgi i).symm, hH i⟩
  exact ⟨g, ⟨J⟩, hg⟩

/-- Injectivity of Hurewicz at a single target basepoint gives homotopy
classification of maps out of finite bouquets by their top homology map. -/
theorem sphereBouquet_homotopic_of_homologyMap_eq [PathConnectedSpace X]
    {n b : ℕ} (hn : 0 < n) (x : X)
    (w : integralSingularHomology n (EuclideanSphereModel n))
    (hinj : Function.Injective (sphericalHurewicz hn x w))
    (f g : C(SphereBouquet n b, X))
    (h : integralSingularHomologyMap n f = integralSingularHomologyMap n g) :
    f.Homotopic g := by
  obtain ⟨f', hff', hf⟩ := sphereBouquet_exists_homotopic_based hn f x
  obtain ⟨g', hgg', hg⟩ := sphereBouquet_exists_homotopic_based hn g x
  have hm := (integralSingularHomologyMap_eq_of_homotopic n hff').symm.trans
    (h.trans (integralSingularHomologyMap_eq_of_homotopic n hgg'))
  obtain ⟨H, _⟩ := sphereBouquet_homotopy_of_summands f' g' (ContinuousMap.const I x)
    hf.symm hg.symm fun i => by
      let S := sphereBouquetSummand n b i
      let F := f'.comp S
      let G := g'.comp S
      have hF : F (euclideanSphereBasepoint n) = x :=
        (congrArg f' (sphereBouquetSummand_basepoint n b i)).trans hf
      have hG : G (euclideanSphereBasepoint n) = x :=
        (congrArg g' (sphereBouquetSummand_basepoint n b i)).trans hg
      let a := sphereMapCubeLoop F hF
      let b' := sphereMapCubeLoop G hG
      have he : integralSingularHomologyMap n F = integralSingularHomologyMap n G := by
        dsimp only [F, G]
        rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp, hm]
      have heq : sphericalHurewicz hn x w (cubeLoopClass a) =
          sphericalHurewicz hn x w (cubeLoopClass b') := by
        dsimp only [a, b']
        rw [sphericalHurewicz_sphereMap, sphericalHurewicz_sphereMap, he]
      obtain ⟨J⟩ := cubeLoopSphereMap_homotopicRel hn (Quotient.exact (hinj heq))
      let J' := J.cast (cubeLoopSphereMap_sphereMapCubeLoop hn F hF)
        (cubeLoopSphereMap_sphereMapCubeLoop hn G hG)
      exact ⟨J'.toHomotopy, fun t => (J'.eq_fst t (Set.mem_singleton _)).trans hF⟩
  exact hff'.trans ((show f'.Homotopic g' from ⟨H⟩).trans hgg'.symm)


/-- For maps from a positive-dimensional sphere into a simply connected
space, an unbased homotopy between maps agreeing at the basepoint can be
made stationary there. -/
theorem sphereMap_homotopicRel_of_homotopic [SimplyConnectedSpace X] {n : ℕ} (hn : 0 < n)
    {f g : C(EuclideanSphereModel n, X)} (hpoint : f (euclideanSphereBasepoint n) =
      g (euclideanSphereBasepoint n)) (h : f.Homotopic g) :
    f.HomotopicRel g {euclideanSphereBasepoint n} := by
  obtain ⟨H⟩ := h
  let p := euclideanSphereBasepoint n
  let x := f p
  let F : C(EuclideanSphereModel n, C(I, X)) := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let L : Path x x :=
    ⟨F p, H.map_zero_left p, (H.map_one_left p).trans hpoint.symm⟩
  obtain ⟨J⟩ := SimplyConnectedSpace.paths_homotopic L (Path.refl x)
  let P : Path (F p) (ContinuousMap.const I x) := ⟨J.toContinuousMap.curry,
    ContinuousMap.ext fun t => J.apply_zero t, ContinuousMap.ext fun t => J.apply_one t⟩
  obtain ⟨G, K, hK⟩ := sphereMap_homotopy_along_basepoint_path hn F P
  let ev (t : I) : C(C(I, X), X) := ⟨fun m => m t, continuous_eval_const t⟩
  have hg (t : I) : G p t = x := by
    have hc := congrArg (fun m : C(I, X) => m t) ((K.apply_one p).symm.trans (hK 1))
    exact hc.trans (congrArg (fun m : C(I, X) => m t) P.target)
  have he₀ : (ev 0).comp F = f := ContinuousMap.ext fun z => H.apply_zero z
  have he₁ : (ev 1).comp F = g := ContinuousMap.ext fun z => H.apply_one z
  let H₀ : f.HomotopyRel ((ev 0).comp G) {p} :=
    { toHomotopy := ((ContinuousMap.Homotopy.refl (ev 0)).comp K).cast he₀ rfl
      prop' := fun t z hz => by
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact (congrArg (fun m : C(I, X) => m 0) (hK t)).trans (J.source t) }
  let H₁ : g.HomotopyRel ((ev 1).comp G) {p} :=
    { toHomotopy := ((ContinuousMap.Homotopy.refl (ev 1)).comp K).cast he₁ rfl
      prop' := fun t z hz => by
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ((congrArg (fun m : C(I, X) => m 1) (hK t)).trans (J.target t)).trans hpoint }
  let Hmid : ((ev 0).comp G).HomotopyRel ((ev 1).comp G) {p} :=
    { toFun := fun z => G z.2 z.1
      continuous_toFun := continuous_eval.comp
        ((G.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun t z hz => by
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact (hg t).trans (hg 0).symm }
  exact ⟨H₀.trans (Hmid.trans H₁.symm)⟩

/-- Injectivity at the canonical point of a sphere bouquet transports
along an unbased homotopy equivalence of simply connected spaces. -/
theorem sphericalHurewicz_injective_of_bouquet {n b : ℕ} (hn : 2 ≤ n)
    (w : integralSingularHomology n (EuclideanSphereModel n))
    (E : SphereBouquet n b ≃ₕ X)
    (hB : Function.Injective (sphericalHurewicz (by omega : 0 < n) (sphereBouquetBasepoint n b) w))
    (x : X) : Function.Injective (sphericalHurewicz (by omega : 0 < n) x w) := by
  let hn' : 0 < n := by omega
  let : SimplyConnectedSpace (SphereBouquet n b) := sphereBouquet_simplyConnected n b (by omega)
  let : SimplyConnectedSpace X := E.symm.simplyConnectedSpace
  intro u v huv
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  obtain ⟨b', rfl⟩ := Quotient.exists_rep v
  let F := cubeLoopSphereMap hn' a
  let G := cubeLoopSphereMap hn' b'
  let x₀ := sphereBouquetBasepoint n b
  let S := EuclideanSphereModel n
  let p := euclideanSphereBasepoint n
  let f := E.invFun.comp F
  let g := E.invFun.comp G
  let P := PathConnectedSpace.somePath (f p) x₀
  let Q := PathConnectedSpace.somePath (g p) x₀
  obtain ⟨f', H, hH⟩ := sphereMap_homotopy_along_basepoint_path hn' f P
  obtain ⟨g', J, hJ⟩ := sphereMap_homotopy_along_basepoint_path hn' g Q
  have hf' : f' p = x₀ := (H.map_one_left p).symm.trans ((hH 1).trans P.target)
  have hg' : g' p = x₀ := (J.map_one_left p).symm.trans ((hJ 1).trans Q.target)
  let A := sphereMapCubeLoop f' hf'
  let B := sphereMapCubeLoop g' hg'
  have hab : integralSingularHomologyMap n f w = integralSingularHomologyMap n g w := by
    have hc (Z : C(S, X)) :
        integralSingularHomologyMap n (E.invFun.comp Z) w =
          integralSingularHomologyMap n E.invFun (integralSingularHomologyMap n Z w) := by
      rw [integralSingularHomologyMap_comp]
      rfl
    change integralSingularHomologyMap n F w = integralSingularHomologyMap n G w at huv
    exact (hc F).trans ((congrArg (integralSingularHomologyMap n E.invFun) huv).trans (hc G).symm)
  have hAB : sphericalHurewicz hn' x₀ w (cubeLoopClass A) =
      sphericalHurewicz hn' x₀ w (cubeLoopClass B) := by
    dsimp only [A, B]
    rw [sphericalHurewicz_sphereMap, sphericalHurewicz_sphereMap,
      ← integralSingularHomologyMap_eq_of_homotopic n ⟨H⟩,
      ← integralSingularHomologyMap_eq_of_homotopic n ⟨J⟩]
    exact hab
  obtain ⟨K⟩ := cubeLoopSphereMap_homotopicRel hn' (Quotient.exact (hB hAB))
  have hk : f'.Homotopic g' := ⟨K.toHomotopy.cast
    (cubeLoopSphereMap_sphereMapCubeLoop hn' f' hf') (cubeLoopSphereMap_sphereMapCubeLoop hn' g' hg')⟩
  have hfg : f.Homotopic g := (show f.Homotopic f' from ⟨H⟩).trans
    (hk.trans (show g.Homotopic g' from ⟨J⟩).symm)
  have hs : F.Homotopic G := by
    have hF := E.right_inv.comp (Homotopic.refl F)
    have hG := E.right_inv.comp (Homotopic.refl G)
    have hr := hF.symm.trans ((Homotopic.refl E.toFun).comp hfg)
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hr.trans hG
  have hs' : F p = G p := (cubeLoopSphereMap_apply_basepoint hn' a).trans
    (cubeLoopSphereMap_apply_basepoint hn' b').symm
  obtain ⟨M⟩ := sphereMap_homotopicRel_of_homotopic hn' hs' hs
  have hF : F.comp (cubeBoundarySphere n) = a.val :=
    ContinuousMap.ext (cubeLoopSphereMap_apply_quotient hn' a)
  have hG : G.comp (cubeBoundarySphere n) = b'.val :=
    ContinuousMap.ext (cubeLoopSphereMap_apply_quotient hn' b')
  apply Quotient.sound
  exact ⟨{ toHomotopy := (M.toHomotopy.compContinuousMap (cubeBoundarySphere n)).cast hF hG
           prop' := fun t z hz => by
             change M (t, cubeBoundarySphere n z) = a z
             rw [cubeBoundarySphere_on_boundary hz]
             exact (M.eq_fst t (Set.mem_singleton _)).trans
               ((cubeLoopSphereMap_apply_basepoint hn' a).trans (GenLoop.boundary a z hz).symm) }⟩


open CategoryTheory

/-- For a sphere bouquet and a target with that same sphere dimension in
its bouquet model, top homology detects homotopy equivalences provided
the Hurewicz maps at the specified basepoints are injective. -/
theorem sphereBouquet_homotopyEquiv_of_homologyIso_of_hurewiczInjective
    {n a b : ℕ} (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ)
    (E : SphereBouquet n b ≃ₕ X)
    (hB : Function.Injective (sphericalHurewicz (by omega : 0 < n)
      (sphereBouquetBasepoint n b) (e.inv (1 : ℤ))))
    (hA : Function.Injective (sphericalHurewicz (by omega : 0 < n)
      (sphereBouquetBasepoint n a) (e.inv (1 : ℤ))))
    (F : C(SphereBouquet n a, X)) [IsIso (integralSingularHomologyMap n F)] :
    ∃ H : SphereBouquet n a ≃ₕ X, H.toFun = F := by
  let w := e.inv (1 : ℤ)
  let x := E (sphereBouquetBasepoint n b)
  have hX := sphericalHurewicz_injective_of_bouquet hn w E hB x
  let : PathConnectedSpace (SphereBouquet n a) := sphereBouquet_pathConnectedSpace n (by omega) a
  let : PathConnectedSpace (SphereBouquet n b) := sphereBouquet_pathConnectedSpace n (by omega) b
  let : SimplyConnectedSpace (SphereBouquet n b) := sphereBouquet_simplyConnected n b (by omega)
  let : SimplyConnectedSpace X := E.symm.simplyConnectedSpace
  let u := integralSingularHomologyMap n F
  let v := integralSingularHomologyMap n E.toFun
  let v' := integralSingularHomologyMap n E.invFun
  have huv : v' ≫ v = 𝟙 _ := by
    have h := integralSingularHomologyMap_eq_of_homotopic n E.right_inv
    rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_id] at h
    exact h
  obtain ⟨G₀, _, hG₀⟩ :=
    sphereBouquet_exists_map_realizing_homologyHom hn e b
      (sphereBouquet_sphericalHurewicz_surjective hn e a) (v ≫ inv u)
  let G := G₀.comp E.invFun
  have hG : integralSingularHomologyMap n G = inv u := by
    dsimp only [G]
    rw [integralSingularHomologyMap_comp, hG₀, ← Category.assoc]
    change (v' ≫ v) ≫ inv u = inv u
    rw [huv, Category.id_comp]
  have hL : (G.comp F).Homotopic (ContinuousMap.id _) := by
    apply sphereBouquet_homotopic_of_homologyMap_eq (by omega) _ w hA
    rw [integralSingularHomologyMap_comp, hG, integralSingularHomologyMap_id]
    exact IsIso.hom_inv_id u
  have hR₀ : ((F.comp G).comp E.toFun).Homotopic E.toFun := by
    apply sphereBouquet_homotopic_of_homologyMap_eq (by omega) x w hX
    rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp, hG]
    change v ≫ inv u ≫ u = v
    rw [IsIso.inv_hom_id, Category.comp_id]
  have hR₁ : ((F.comp G).comp (E.toFun.comp E.invFun)).Homotopic (E.toFun.comp E.invFun) := by
    simpa only [ContinuousMap.comp_assoc] using hR₀.comp (Homotopic.refl E.invFun)
  have hR₂ : ((F.comp G).comp (E.toFun.comp E.invFun)).Homotopic (F.comp G) := by
    simpa only [ContinuousMap.comp_id] using (Homotopic.refl (F.comp G)).comp E.right_inv
  exact ⟨⟨F, G, hL, hR₂.symm.trans (hR₁.trans E.right_inv)⟩, rfl⟩


end
end DaisyRips
