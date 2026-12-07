/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Lake
open Lake DSL

package daisyRips where
  -- Some project files use the module system alongside ordinary imports.
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib DaisyRips where
  roots := #[`DaisyRips]
  globs := #[`DaisyRips.*]

-- The audit is also built as a dependency of Comparator.Solution.
lean_lib AxiomAudit

-- The statement placeholders belong to this nondefault library.
lean_lib Comparator where
  globs := #[`Comparator.+]
