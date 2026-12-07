/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SubdivisionChainMap
import DaisyRips.Homology.SingularSimplexContraction
import DaisyRips.Homology.SubdivisionHomotopyAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{w} C] (R : C)

noncomputable abbrev subdivisionSingularChains (X : TopCat.{w}) : ChainComplex C ℕ :=
  (TopCat.toSSet.obj X).chainComplex R

noncomputable abbrev subdivisionSingularMap {X Y : TopCat.{w}} (f : X ⟶ Y) :
    subdivisionSingularChains R X ⟶ subdivisionSingularChains R Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) R

noncomputable def singularIdentitySimplex (n : ℕ) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n))).obj
      (Opposite.op (SimplexCategory.mk n)) := ULift.up (𝟙 _)

/-- Extend an actual universal simplex-chain morphism along each actual
singular simplex. This construction has explicit carrier factorization. -/
noncomputable def singularUniversalExtension (n m : ℕ)
    (b : R ⟶ (subdivisionSingularChains R
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n))).X m) (X : TopCat.{w}) :
    (subdivisionSingularChains R X).X n ⟶ (subdivisionSingularChains R X).X m :=
  Sigma.desc (fun s => b ≫ (subdivisionSingularMap R s.down).f m)

@[reassoc (attr := simp)] theorem ι_singularUniversalExtension (n m : ℕ)
    (b : R ⟶ (subdivisionSingularChains R
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n))).X m) (X : TopCat.{w})
    (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ singularUniversalExtension R n m b X =
      b ≫ (subdivisionSingularMap R s.down).f m := Sigma.ι_comp_desc _ _

theorem singularUniversalExtension_naturality (n m : ℕ)
    (b : R ⟶ (subdivisionSingularChains R
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n))).X m)
    {X Y : TopCat.{w}} (f : X ⟶ Y) :
    singularUniversalExtension R n m b X ≫ (subdivisionSingularMap R f).f m =
      (subdivisionSingularMap R f).f n ≫ singularUniversalExtension R n m b Y := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [←Category.assoc, ι_singularUniversalExtension, Category.assoc]
  conv_rhs => rw [←Category.assoc]
  rw [SSet.ι_chainComplexMap_f, ι_singularUniversalExtension]
  have hs : (((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n))) s).down =
      s.down ≫ f := rfl
  rw [hs]
  simp only [subdivisionSingularMap, SSet.chainComplexMap, Functor.map_comp,
    HomologicalComplex.comp_f]

@[reassoc (attr := simp)] theorem singularIdentityGenerator_push (n : ℕ)
    (X : TopCat.{w}) (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n))).ιChainComplex
        (singularIdentitySimplex n) ≫ (subdivisionSingularMap R s.down).f n =
      (TopCat.toSSet.obj X).ιChainComplex s := by
  rw [SSet.ι_chainComplexMap_f]
  rfl

noncomputable def subdivisionResidualDegree (X : TopCat.{w}) (n : ℕ)
    (T : (subdivisionSingularChains R X).X n ⟶ (subdivisionSingularChains R X).X (n+1)) :
    (subdivisionSingularChains R X).X (n+1) ⟶ (subdivisionSingularChains R X).X (n+1) :=
  signedSubdivisionDegree R X (n+1) - 𝟙 _ -
    (subdivisionSingularChains R X).d (n+1) n ≫ T

variable [HasZeroObject C]

noncomputable abbrev subdivisionSimplexContraction (n : ℕ) :
    _root_.HomotopyEquiv
      (subdivisionSingularChains R (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n)))
      ((ChainComplex.single₀ C).obj (∐ (fun _ : ULift.{w} Unit => R))) :=
  singularSimplexChainContraction R n

/-- Actual recursive universal fillers. The recursion uses the actual
chain homotopy of each topological simplex, with zero component in degree
zero; its homotopy equation is proved below, not assumed here. -/
noncomputable def subdivisionHomotopyDegree : (n : ℕ) → (X : TopCat.{w}) →
    (subdivisionSingularChains R X).X n ⟶ (subdivisionSingularChains R X).X (n+1) := fun n =>
  match n with
  | 0 => fun _ => 0
  | n+1 => fun X =>
      let Y := SimplexCategory.toTop.{w}.obj (SimplexCategory.mk (n+1))
      let z := (TopCat.toSSet.obj Y).ιChainComplex (singularIdentitySimplex (n+1)) ≫
        subdivisionResidualDegree R Y n (subdivisionHomotopyDegree n Y)
      let H := (subdivisionSimplexContraction R (n+1)).homotopyHomInvId.symm
      singularUniversalExtension R (n+1) (n+2) (z ≫ H.hom (n+1) (n+2)) X

@[simp] theorem subdivisionHomotopyDegree_zero (X : TopCat.{w}) :
    subdivisionHomotopyDegree R 0 X = 0 := rfl

theorem subdivisionHomotopyDegree_naturality (n : ℕ) {X Y : TopCat.{w}} (f : X ⟶ Y) :
    subdivisionHomotopyDegree R n X ≫ (subdivisionSingularMap R f).f (n+1) =
      (subdivisionSingularMap R f).f n ≫ subdivisionHomotopyDegree R n Y := by
  cases n with
  | zero => simp only [subdivisionHomotopyDegree_zero, zero_comp, comp_zero]
  | succ n => exact singularUniversalExtension_naturality R (n+1) (n+2) _ f

theorem subdivisionResidualDegree_naturality (n : ℕ) {X Y : TopCat.{w}} (f : X ⟶ Y) :
    subdivisionResidualDegree R X n (subdivisionHomotopyDegree R n X) ≫
        (subdivisionSingularMap R f).f (n+1) =
      (subdivisionSingularMap R f).f (n+1) ≫
        subdivisionResidualDegree R Y n (subdivisionHomotopyDegree R n Y) := by
  have hterm : (subdivisionSingularChains R X).d (n+1) n ≫
      subdivisionHomotopyDegree R n X ≫ (subdivisionSingularMap R f).f (n+1) =
      (subdivisionSingularMap R f).f (n+1) ≫
        (subdivisionSingularChains R Y).d (n+1) n ≫ subdivisionHomotopyDegree R n Y := by
    rw [subdivisionHomotopyDegree_naturality]
    exact ((subdivisionSingularMap R f).comm_assoc (n+1) n _).symm
  simp only [subdivisionResidualDegree, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [hterm, signedSubdivisionDegree_naturality]

/-- Once the universal residual is an actual cycle, the recursively chosen
actual simplex contraction fills it, and natural pushforward proves the
global degree equation. The cycle assertion is established inductively next. -/
theorem subdivisionHomotopyDegree_step_of_cycle (n : ℕ)
    (hcycle : ∀ X : TopCat.{w},
      subdivisionResidualDegree R X n (subdivisionHomotopyDegree R n X) ≫
        (subdivisionSingularChains R X).d (n+1) n = 0) (X : TopCat.{w}) :
    subdivisionHomotopyDegree R (n+1) X ≫ (subdivisionSingularChains R X).d (n+2) (n+1) =
      subdivisionResidualDegree R X n (subdivisionHomotopyDegree R n X) := by
  let Y := SimplexCategory.toTop.{w}.obj (SimplexCategory.mk (n+1))
  let z : R ⟶ (subdivisionSingularChains R Y).X (n+1) :=
    (TopCat.toSSet.obj Y).ιChainComplex (singularIdentitySimplex (n+1)) ≫
      subdivisionResidualDegree R Y n (subdivisionHomotopyDegree R n Y)
  let H := (subdivisionSimplexContraction R (n+1)).homotopyHomInvId.symm
  let b := z ≫ H.hom (n+1) (n+2)
  have hz : z ≫ (subdivisionSingularChains R Y).d (n+1) n = 0 := by
    dsimp only [z]
    rw [Category.assoc, hcycle Y, comp_zero]
  have hfill : b ≫ (subdivisionSingularChains R Y).d (n+2) (n+1) = z := by
    exact (positiveCycleFillOfSingleZeroContraction (subdivisionSimplexContraction R (n+1))
      (n+1) (by omega) z (by change z ≫ (subdivisionSingularChains R Y).d (n+1) n = 0; exact hz)).property
  apply SSet.chainComplex_hom_ext
  intro s
  let σ : Y ⟶ X := s.down
  change (TopCat.toSSet.obj X).ιChainComplex s ≫
      (singularUniversalExtension R (n+1) (n+2) b X ≫
        (subdivisionSingularChains R X).d (n+2) (n+1)) = _
  rw [←Category.assoc, ι_singularUniversalExtension, Category.assoc,
    (subdivisionSingularMap R s.down).comm (n+2) (n+1), ←Category.assoc]
  change (b ≫ (subdivisionSingularChains R Y).d (n+2) (n+1)) ≫
    (subdivisionSingularMap R σ).f (n+1) = _
  rw [hfill]
  dsimp only [z]
  rw [Category.assoc, subdivisionResidualDegree_naturality R n σ,
    ←Category.assoc, singularIdentityGenerator_push]

/-- Induction proves every universal residual is a cycle, starting with
the proved degree-zero identity. Each step uses the actual simplex filler. -/
theorem subdivisionHomotopyDegree_step (n : ℕ) (X : TopCat.{w}) :
    subdivisionHomotopyDegree R (n+1) X ≫ (subdivisionSingularChains R X).d (n+2) (n+1) =
      subdivisionResidualDegree R X n (subdivisionHomotopyDegree R n X) := by
  induction n generalizing X with
  | zero =>
    apply subdivisionHomotopyDegree_step_of_cycle R 0 ?_ X
    intro Y
    exact subdivisionResidual_cycle_one (signedSubdivisionChainMap R Y)
      (signedSubdivisionChainMap_f_zero R Y) _ (subdivisionHomotopyDegree_zero R Y)
  | succ n ih =>
    apply subdivisionHomotopyDegree_step_of_cycle R (n+1) ?_ X
    intro Y
    apply subdivisionResidual_cycle_succ (signedSubdivisionChainMap R Y) n
      (subdivisionHomotopyDegree R (n+1) Y) (subdivisionHomotopyDegree R n Y)
    have h := ih Y
    dsimp only [subdivisionResidualDegree] at h
    change signedSubdivisionDegree R Y (n+1) = _
    rw [h]
    abel

theorem subdivisionHomotopyDegree_equation (n : ℕ) (X : TopCat.{w}) :
    signedSubdivisionDegree R X (n+1) =
      (subdivisionSingularChains R X).d (n+1) n ≫ subdivisionHomotopyDegree R n X +
        subdivisionHomotopyDegree R (n+1) X ≫ (subdivisionSingularChains R X).d (n+2) (n+1) +
        𝟙 _ := by
  have h := subdivisionHomotopyDegree_step R n X
  dsimp only [subdivisionResidualDegree] at h
  rw [h]
  abel

/-- ACTUAL chain homotopy from signed barycentric subdivision to identity.
No carrier theorem or homotopy existence premise is supplied by the caller. -/
noncomputable def signedSubdivisionHomotopy (X : TopCat.{w}) :
    _root_.Homotopy (signedSubdivisionChainMap R X) (𝟙 (subdivisionSingularChains R X)) :=
  homotopyOfSubdivisionDegreeEquations (signedSubdivisionChainMap R X)
    (fun n => subdivisionHomotopyDegree R n X)
    (subdivisionHomotopyDegree_zero R X) (signedSubdivisionChainMap_f_zero R X)
    (fun n => subdivisionHomotopyDegree_equation R n X)

@[simp] theorem signedSubdivisionHomotopy_component (X : TopCat.{w}) (n : ℕ) :
    (signedSubdivisionHomotopy R X).hom n (n+1) = subdivisionHomotopyDegree R n X := by
  simp only [signedSubdivisionHomotopy, homotopyOfSubdivisionDegreeEquations,
    degreeRaisingComponent_succ]

/-- The actual signed chain endomorphism is a chain homotopy equivalence;
identity is its chosen homotopy inverse. -/
noncomputable def signedSubdivisionChainHomotopyEquiv (X : TopCat.{w}) :
    _root_.HomotopyEquiv (subdivisionSingularChains R X) (subdivisionSingularChains R X) where
  hom := signedSubdivisionChainMap R X
  inv := 𝟙 _
  homotopyHomInvId := by simpa only [Category.comp_id] using signedSubdivisionHomotopy R X
  homotopyInvHomId := by simpa only [Category.id_comp] using signedSubdivisionHomotopy R X

variable [CategoryWithHomology C]

theorem signedSubdivision_homologyMap_eq_id (X : TopCat.{w}) (n : ℕ) :
    HomologicalComplex.homologyMap (signedSubdivisionChainMap R X) n = 𝟙 _ := by
  simpa only [HomologicalComplex.homologyMap_id] using
    (signedSubdivisionHomotopy R X).homologyMap_eq n

/-- Quasi-isomorphism of the actual signed endomorphism; this is not a
quasi-isomorphism claim for the distinct small-to-all chain inclusion. -/
theorem signedSubdivisionChainMap_quasiIso (X : TopCat.{w}) :
    QuasiIso (signedSubdivisionChainMap R X) :=
  (signedSubdivisionChainHomotopyEquiv R X).quasiIso_hom

end DaisyRips
