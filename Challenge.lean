module

public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.Topology.DerivedSet

public section

/-!
# The first limit point of Mahler measures of nonreciprocal irreducibles

This file states the irreducible form of Boyd's first-limit-point conjecture
using only standard Mathlib definitions.

For an integer polynomial `p : ℤ[X]` with nonzero constant term `p.coeff 0 ≠ 0`,
`p` is nonreciprocal when `p.reverse ≠ p` and `p.reverse ≠ -p`. Let `S` be the
set of multiplicative Mahler measures of irreducible nonreciprocal integer
polynomials with nonzero constant term. We assert that the least accumulation
point of `S` in `ℝ` (with its standard topology) is the two-variable Mahler
measure `M(1 + x + y) = 1.38135644...`.

* `BoydFirstLimit.first_limit` states this directly in terms of Mathlib's
  `derivedSet`, `Polynomial.mahlerMeasure`, and `Real.circleAverage`.
* `BoydFirstLimit.irreducible_boyd` unfolds all conventions into coefficients,
  complex roots with multiplicity, punctured real neighborhoods, and iterated
  angular integrals on `[0, 2π]`.
-/

open scoped Polynomial

/-- The irreducible form of Boyd's first-limit-point conjecture: the derived set
of multiplicative Mahler measures of irreducible nonreciprocal integer polynomials
with nonzero constant term has least element `M(1 + x + y)`. -/
theorem BoydFirstLimit.first_limit :
    IsLeast
      (derivedSet {r : ℝ | ∃ p : ℤ[X],
        (Irreducible p ∧ p.coeff 0 ≠ 0 ∧ p.reverse ≠ p ∧ p.reverse ≠ -p) ∧
        (p.map (Int.castRingHom ℂ)).mahlerMeasure = r})
      (Real.exp (Real.circleAverage (fun z : ℂ =>
        Real.circleAverage (fun w : ℂ => Real.log ‖1 + z + w‖) 0 1) 0 1)) := by
  sorry

/-- The same theorem with all definitions unfolded into coefficients, complex
roots with multiplicity, punctured real neighborhoods, and iterated angular
integrals. -/
theorem BoydFirstLimit.irreducible_boyd :
    let L := Real.exp ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
      (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi,
        Real.log ‖1 + Complex.exp (t * Complex.I) + Complex.exp (s * Complex.I)‖)
    let A := fun x : ℝ => ∀ ε : ℝ, 0 < ε →
      ∃ P : ℤ[X], Irreducible P ∧ P.eval 0 ≠ 0 ∧
        (∃ i ≤ P.natDegree, P.coeff (P.natDegree - i) ≠ P.coeff i) ∧
        (∃ j ≤ P.natDegree, P.coeff (P.natDegree - j) ≠ -P.coeff j) ∧
        let F := P.map (Int.castRingHom ℂ)
        let m := ‖F.leadingCoeff‖ * (F.roots.map (fun z => max 1 ‖z‖)).prod
        0 < |m - x| ∧ |m - x| < ε
    A L ∧ ∀ x : ℝ, A x → L ≤ x := by
  sorry
