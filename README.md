# The first limit point of Mahler measures of nonreciprocal irreducibles

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000011.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000011) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25482763.svg)](https://doi.org/10.5281/zenodo.25482763)

[Preprint (hexagon:2612.05457)](https://hexagonmath.org/2612.05457) · [Palomar Registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000011) · [Main theorem](Boyd/FirstLimit.lean#L25) · [Fully expanded statement](Boyd/Explicit.lean#L67) · [Proof guide](PROOF.md) · [Verification](verification/) · [Manuscript PDF](manuscript/Boyd_First_Limit.pdf)

The Lean development proves the irreducible form of Boyd's first-limit-point conjecture. For a polynomial $P\in\mathbb Z[z]$ of degree $d$, put $P^{\mathrm{rev}}(z)=z^dP(z^{-1})$. Let $\mathcal S$ consist of the multiplicative Mahler measures $M(P)$ of polynomials irreducible in $\mathbb Z[z]$ satisfying $P(0)\ne 0$ and $P^{\mathrm{rev}}\ne\pm P$. Then

$$
\min \mathcal S' = M(1+x+y) = 1.38135644\ldots,
$$

where $\mathcal S'$ is the set of accumulation points of **distinct real values**. The theorem imposes no monicity or degree bound. The case allowing arbitrary reducible polynomials lies outside its scope. See [Boyd's account of the question](https://ems.press/content/book-chapter-files/27392#page=4).

## Reading the theorem

The entry point is `import Boyd`. The main theorem has no hypotheses.

```lean
theorem first_limit : IsLeast (derivedSet spectrum) rho :=
  ⟨rho_mem_derivedSet, fun _ hx => rho_le_of_mem_derivedSet hx⟩
```

* [Statement.lean](Boyd/Statement.lean) defines the spectrum and the iterated logarithmic integral for $\rho$. It identifies the derived-set condition with a punctured-neighborhood test using the complex roots with multiplicity.
* [FirstLimit.lean](Boyd/FirstLimit.lean) combines the lower bound with a sequence of irreducible trinomials converging to $\rho$.
* [Explicit.lean](Boyd/Explicit.lean) states `FirstLimit.irreducible_boyd` entirely in terms of coefficients, complex roots, real inequalities, and angular integrals. It also proves integrability at both stages of the iterated integral.

The [manuscript](manuscript/en/Boyd_First_Limit.tex) cites a bounded-relations theorem of Bombieri, Masser and Zannier. The [Lean proof](Boyd/Curves/CommonComponents.lean#L98) establishes the instance needed for monomial substitutions in every finite dimension. The [proof guide](PROOF.md) explains the argument for common curves and the scope of this auxiliary result. Independent peer review of the manuscript is pending.

## Building and checking

With Git and [Elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root. The project pins Lean and Mathlib to version 4.37.0.

```sh
lake exe cache get
lake --wfail build
```

The full source audit requires Python 3.10 or later and only the Python standard library.

```sh
lake env python scripts/verify.py
```

It rebuilds every project module in a new temporary directory, checks the theorem against a separately written statement, inspects the transitive axiom dependencies of all project declarations, and replays the modules with `leanchecker`. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. See the [recorded audit](verification/lean.txt).

A separate [export check](scripts/check_export.py) sends the theorem bodies and their dependencies to checkers that start from the export alone. See [verification instructions](verification/README.md) for the commands and results.

## Manuscript

The [PDF](manuscript/Boyd_First_Limit.pdf) is typeset with the `aomart` document class. To rebuild it, run `latexmk -pdf Boyd_First_Limit.tex` in [manuscript/en](manuscript/en/). The [rational-arithmetic script](scripts/verify_first_limit.py) reproduces auxiliary estimates from the drafts. The Lean proof is independent of the script.
