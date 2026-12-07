# Daisy Rips formalization in Lean

This project formalizes the homotopy types of Vietoris–Rips complexes of finite
Boolean downsets at scales two and three, along with sphere-count formulas and
Tutte-polynomial results for matroids.

Extract the Zenodo source ZIP or clone the GitHub repository, then run the
Lake commands below from `lean/`. The dependency pins are in
[`lean-toolchain`](lean/lean-toolchain) and [`lake-manifest.json`](lean/lake-manifest.json).

Please cite version `0.0.0` using DOI
[10.5281/zenodo.24927535](https://doi.org/10.5281/zenodo.24927535). Citation
metadata is in [CITATION.cff](CITATION.cff).

The maintained Lean source files are licensed under the [Apache License 2.0](LICENSE).

**AI-use disclosure.** OpenAI Codex assisted with developing Lean proofs,
refactoring the formalization, and editing its documentation. Lean's kernel
checks the formal proof terms. The axiom audit and Comparator replay are
described below.

## Sources

Source paths in this section are relative to `lean/`.

- `DaisyRips/Combinatorics/`: Boolean downsets, graphs, cliques and sphere counts.
- `DaisyRips/Topology/`: realizations, homotopies, attachments and sphere models.
- `DaisyRips/Homology/`: singular chains, subdivision and integral homology.
- `DaisyRips/Matroid/`: circuit/Tutte formulas and fixed-girth comparisons.
  Corank-specific results live under `CorankFour/`, `CorankSeven/`, etc.;
  `Minimum.lean` contains the final minimum results.
- `DaisyRips/Certificates/`: exact arithmetic, certificate checks and literal data,
  grouped by corank and stage. Shared arithmetic is under `Shared/`.

Module paths match their filenames, for example
`DaisyRips.Matroid.CorankSeven.Minimum` and
`DaisyRips.Certificates.CorankThree.WeightedLines`.

`import DaisyRips` loads the main fixed-girth, sphere-count and Tutte results.
The Lake default target discovers and builds **all** modules under `DaisyRips/`,
including the separate certificate developments; adding a module requires no
manual root-list entry. `AxiomAudit.lean` checks the axiom dependencies of
production declarations and prints the dependencies of its named results.
The layout check ensures its imports reach every production module.

## Checks

Install Elan and Git. The first command retrieves the pinned Mathlib build
cache. A full rebuild includes expensive exact certificate checks.

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

### Source layout

Use Python 3.9 or newer to check the source layout and target registry from the
repository root.

```sh
python3 tools/check_lean_layout.py
python3 -B -W error -m unittest discover -s tools -p 'test_check_lean_layout.py'
```

### Comparator

`Comparator/Challenge.lean` states the results selected for replay. They cover
the bouquet and homology theorems, the matroid circuit formula, the Tutte
results, deletion–contraction, the fixed-girth minimum, the induced-cube
formula, and the scale-three marked splitting, exact ranks and wedge
theorems. The flag wedge and its fourth integral Betti number have explicit
face-size formulas.
`scaleThreeRips_downset_wedge` uses `scaleThreeReplacementCount` for the
four-sphere multiplicity of any nonempty Boolean downset and counts one
seven-sphere for each coordinate four-cube.
`scaleThreeReplacementCount_eq_sum_choose_of_flag` identifies its value with the
four-sphere count for flag downsets.
`Comparator/Solution.lean` takes each statement and proof from its production
declaration. The challenge's placeholders are confined to the separate
Comparator library.

The ordinary Tutte results cover elementary-split matroids, matroids with
uniform reduced cores, and graphic Schubert matroids. They also cover matroids
that exclude both a loop plus a triangle and its dual, a coloop plus a
three-element parallel class. For these matroids, the Tutte polynomial
determines the nullity-one profile, circuit polynomial, and sphere count. The
production axiom audit includes the paving-or-parallel-pair classification for
this class and the single capacity constraint for graphic Schubert cores.

Install Bubblewrap and run the following command from `lean/` on Linux. If
`bwrap` is outside `PATH`, set `COMPARATOR_BWRAP` to the executable’s path. On NixOS,
put the real package `bin` directories for Git and coreutils on `PATH` if
they are available only through `/run`. Comparator hides `/run` in the
sandbox.

```sh
lake comparator
```

Building `Comparator.Solution` runs the production axiom audit as a dependency.
Comparator compares the elaborated statements and their definitions, checks that
the solution proofs use only the axioms permitted by `comparator.json`, and
replays the proofs through Lean's default kernel. This snapshot configures 53
replay targets.

### Fixed-girth comparison

The [general fixed-girth theorem](lean/DaisyRips/Matroid/FixedGirthMinimum.lean)
gives the minimum and equality criterion in arbitrary corank. The minimum
theorems in coranks three through thirteen specialize it. Separate weighted
dual estimates give explicit corank-three gap bounds, including the
[certificate for caps 8–40](lean/DaisyRips/Matroid/CorankThree/QuantitativeGap.lean).

See [RankIncidence.lean](lean/DaisyRips/Matroid/RankIncidence.lean) and
[RankIncidenceLoss.lean](lean/DaisyRips/Matroid/RankIncidenceLoss.lean) for the
rank-independent incidence and loss formulas.

## Module paths

Anonymous local instances are private to their defining modules. This prevents
generated declaration-name collisions when modules are imported together.
Use `private local instance` for anonymous file-local instances in new modules.
The layout checker enforces this convention.
