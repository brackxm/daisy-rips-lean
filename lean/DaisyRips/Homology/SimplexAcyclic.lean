/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.SingleHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- The actual standard-simplex extra degeneracy, after taking free chains,
contracts its genuine chain complex to the augmentation object in degree zero. -/
noncomputable def simplexChainHomotopyEquivSingleZero (R : C) (n : ℕ) :
    _root_.HomotopyEquiv ((Δ[n] : SSet.{w}).chainComplex R)
      ((ChainComplex.single₀ C).obj ((sigmaConst.obj R).obj (terminal (Type w)))) :=
  ((SSet.Augmented.StandardSimplex.extraDegeneracy ⦋n⦌).map
    (sigmaConst.obj R)).homotopyEquiv

/-- Actual positive-degree simplicial homology of the full standard simplex
vanishes. The proof uses an actual chain contraction, not its dimension alone. -/
theorem simplexHomology_isZero (R : C) (n k : ℕ) (hk : k≠0) :
    IsZero ((Δ[n] : SSet.{w}).homology R k) :=
  (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
    ((sigmaConst.obj R).obj (terminal (Type w))) k hk).of_iso
      ((simplexChainHomotopyEquivSingleZero R n).toHomologyIso k)

end DaisyRips
