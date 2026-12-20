module

public import Boyd.FirstLimit

@[expose] public section

/-!
# The theorem in coefficients, complex roots and two angles

The last theorem has no project-specific definitions in its statement.
The two coefficient tests compare the reversed list with both signs of
the original list. The two strict inequalities exclude the proposed
limit itself, even when many polynomials have the same measure.
-/

open Polynomial Real
open scoped Polynomial
noncomputable section
namespace FirstLimit

/-- The logarithm in the inner integral is integrable for every outer angle. -/
theorem inner_integrable (x : ℂ) :
    IntervalIntegrable (fun t : ℝ => log ‖1 + x + Complex.exp (t * Complex.I)‖)
      MeasureTheory.volume 0 (2 * π) := by
  have h (z : ℂ) : (C (1 + x) + X : ℂ[X]).eval z = 1 + x + z := by
    rw [eval_add, eval_C, eval_X]
  have hi := (C (1 + x) + X : ℂ[X]).intervalIntegrable_mahlerMeasure
  simp_rw [h] at hi
  simpa only [circleMap, Complex.ofReal_one, one_mul, zero_add] using hi

/-- Jensen's formula makes the outer integrand continuous, even at x = -1. -/
theorem outer_integrable :
    IntervalIntegrable (fun t : ℝ =>
      circleAverage (fun y : ℂ => log ‖1 + Complex.exp (t * Complex.I) + y‖) 0 1)
      MeasureTheory.volume 0 (2 * π) := by
  have h (x : ℂ) : circleAverage (fun y : ℂ => log ‖1 + x + y‖) 0 1 =
      posLog ‖1 + x‖ := by
    simpa only [logMahlerMeasure_def, eval_add, eval_X, eval_C, add_comm (1 + x)]
      using logMahlerMeasure_X_add_C (1 + x)
  simp_rw [h]
  apply Continuous.intervalIntegrable
  fun_prop

theorem rho_by_angles :
    rho = exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ s in (0 : ℝ)..2 * π,
        log ‖1 + Complex.exp (t * Complex.I) + Complex.exp (s * Complex.I)‖) := by
  simp only [rho, circleAverage_def, smul_eq_mul, circleMap, Complex.ofReal_one, one_mul, zero_add]

private theorem reversal_criterion (P Q : ℤ[X]) (h : Q.natDegree ≤ P.natDegree) :
    P.reverse ≠ Q ↔ ∃ i ≤ P.natDegree, P.coeff (P.natDegree - i) ≠ Q.coeff i := by
  constructor
  · intro hn
    by_contra! he
    apply hn
    ext i
    by_cases hi : i ≤ P.natDegree
    · rw [coeff_reverse, revAt_le hi, he i hi]
    · have ht := lt_of_not_ge hi
      rw [coeff_eq_zero_of_natDegree_lt (P.reverse_natDegree_le.trans_lt ht),
          coeff_eq_zero_of_natDegree_lt (h.trans_lt ht)]
  · rintro ⟨i,hi,hne⟩ he
    exact hne (by rw [← he, coeff_reverse, revAt_le hi])

/-- Boyd's first-limit-point conjecture for irreducible integer polynomials,
with all conventions expanded. -/
theorem irreducible_boyd :
    let L := exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ s in (0 : ℝ)..2 * π,
        log ‖1 + Complex.exp (t * Complex.I) + Complex.exp (s * Complex.I)‖)
    let A := fun x : ℝ => ∀ ε : ℝ, 0 < ε →
      ∃ P : ℤ[X], Irreducible P ∧ P.eval 0 ≠ 0 ∧
        (∃ i ≤ P.natDegree, P.coeff (P.natDegree - i) ≠ P.coeff i) ∧
        (∃ j ≤ P.natDegree, P.coeff (P.natDegree - j) ≠ -P.coeff j) ∧
        let F := P.map (Int.castRingHom ℂ)
        let m := ‖F.leadingCoeff‖ * (F.roots.map (fun z => max 1 ‖z‖)).prod
        0 < |m - x| ∧ |m - x| < ε
    A L ∧ ∀ x : ℝ, A x → L ≤ x := by
  intro L A
  have hL : L = rho := rho_by_angles.symm
  have hA : A = clusterByRoots := by
    have h₁ (P : ℤ[X]) := reversal_criterion P P le_rfl
    have h₂ (P : ℤ[X]) := reversal_criterion P (-P) (by simp)
    funext x
    simp only [A, clusterByRoots, h₁, h₂, coeff_neg]
  rw [hL, hA]
  exact first_limit_by_roots

end FirstLimit
