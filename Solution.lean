module

public import Boyd

public section

/-!
# Proved solution

This module imports the complete unconditional Lean 4 development in `Boyd` and
establishes the exact theorem statements advertised in `Challenge.lean`.
-/

open scoped Polynomial

theorem BoydFirstLimit.first_limit :
    IsLeast
      (derivedSet {r : ℝ | ∃ p : ℤ[X],
        (Irreducible p ∧ p.coeff 0 ≠ 0 ∧ p.reverse ≠ p ∧ p.reverse ≠ -p) ∧
        (p.map (Int.castRingHom ℂ)).mahlerMeasure = r})
      (Real.exp (Real.circleAverage (fun z : ℂ =>
        Real.circleAverage (fun w : ℂ => Real.log ‖1 + z + w‖) 0 1) 0 1)) :=
  FirstLimit.first_limit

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
    A L ∧ ∀ x : ℝ, A x → L ≤ x :=
  FirstLimit.irreducible_boyd
