# Verification record

The formalization uses Lean 4.37.0 and Mathlib [b19a33db](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The [Lake manifest](../lake-manifest.json) records the nine dependency revisions. The recorded checks were run on Windows with the pinned dependencies already available locally. The audit checks each dependency's Git revision and rejects tracked changes, including when Lake uses local path overrides.

## Reproduction

Run the following commands from the repository root with Git, Elan and Python 3.10 or later.

```sh
lake exe cache get
lake --wfail build
lake env python scripts/verify.py
lake env python scripts/check_export.py --cross-check
```

The first two commands prepare the dependencies and compile the entire `Boyd` library. The checks take longer than an incremental build. The last command creates a temporary proof export of about 730 MiB and runs three checkers in succession. Omitting `--cross-check` runs only the default Lean kernel on the export.

## What was checked

| Check | Evidence |
| --- | --- |
| All 102 project modules build with warnings treated as errors | [Lake build](build.txt) |
| Each Lean file belongs to the import graph of `Boyd` and passes the source scan, including comments | [Source hashes and audit](lean.txt) |
| Two separately elaborated propositions match the formal theorems by definitional equality | [Specification and checks](../scripts/verify.py) |
| All 2,754 project declarations use only the three standard axioms, transitively | [Declaration audit](lean.txt) |
| Lean replays every project module and both generated audit modules against their imports | [Kernel replay](lean.txt) |
| The five exported theorem bodies and their dependencies pass `leanchecker`, `leanchecker-paranoid` and `lean4lean` | [Export and checker outputs](export.txt) |

### Statement comparison

The [source audit](../scripts/verify.py) first elaborates a file that imports only Mathlib. It defines the intended least-element proposition and a second proposition in terms of coefficients, complex roots and angular integrals. After building the project in a temporary directory, Lean checks the following terms.

```lean
example : BoydAudit.expected := FirstLimit.first_limit
example : BoydAudit.byCoefficients := FirstLimit.irreducible_boyd
```

There are no extra arguments to either theorem. The script also checks `FirstLimit.FirstLimitStatement` and the root-product formulation. The source build excludes the project's normal `.lake/build` directory from its search path.

### Axioms and replay

The source audit rejects new axiom declarations in project modules. It applies `Lean.collectAxioms` to every project declaration, including auxiliary declarations, and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. The inspection commands run in a separate generated file. No proof imports that file.

The [export check](../scripts/check_export.py) starts from the ordinary Lake build. It exports the three formulations of the theorem together with the two integrability results and the declarations they depend on. It checks that all five theorem bodies occur and that the exported axiom set is exactly the three names above. The replay processes read the export from a temporary directory with `LEAN_PATH` removed. The count reported by `lean4lean` includes dependencies from Lean and Mathlib, while the declaration audit counts only the project itself.

### Manuscript provenance

[The source hashes](sources.json) identify the nine original draft files used for the proof. They document which texts were consulted. The [proof guide](../PROOF.md) explains the correspondence and the scope of the bounded-relations argument. The [auxiliary arithmetic check](../scripts/verify_first_limit.py) is separate from the formal proof.
