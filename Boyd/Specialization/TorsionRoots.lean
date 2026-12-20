module

public import Boyd.Statement
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

open Polynomial
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

open FirstLimit

theorem M_mul (A B : ℤ[X]) : M (A * B) = M A * M B := by
  simp only [M, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]

/-- Normalize the lowest exponent to zero before testing a Laurent factor for
cyclotomicity. -/
theorem normalize_laurent {F : LaurentPolynomial ℤ} (hF : F ≠ 0) :
    ∃ (P : ℤ[X]) (a : ℤ), P.coeff 0 ≠ 0 ∧ F = toLaurent P * LaurentPolynomial.T a := by
  obtain ⟨n, Q, hQ⟩ := F.exists_T_pow
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact hF ((mul_eq_zero.mp hQ.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero)
  have hnorm : ∀ Q : ℤ[X], Q ≠ 0 →
      ∃ (P : ℤ[X]) (d : ℕ), P.coeff 0 ≠ 0 ∧ Q = P * X ^ d := by
    intro Q
    induction Q using (measure Polynomial.natDegree).wf.induction with
    | h Q ih =>
      intro hQ
      by_cases h0 : Q.coeff 0 = 0
      · obtain ⟨S, hS⟩ := X_dvd_iff.mpr h0
        have hSne : S ≠ 0 := fun h => hQ (by simp [hS, h])
        have hdeg : S.natDegree < Q.natDegree := by
          rw [hS, natDegree_mul X_ne_zero hSne, natDegree_X]
          omega
        obtain ⟨P, d, hP, hSd⟩ := ih S hdeg hSne
        refine ⟨P, d + 1, hP, ?_⟩
        rw [hS, hSd, pow_succ]
        ac_rfl
      · exact ⟨Q, 0, h0, by simp⟩
  obtain ⟨P, d, hP, hPd⟩ := hnorm Q hQne
  refine ⟨P, (d : ℤ) - n, hP, ?_⟩
  rw [hPd, map_mul, toLaurent_X_pow] at hQ
  have h := congrArg (fun f => f * LaurentPolynomial.T (-(n : ℤ))) hQ
  simpa only [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one, sub_eq_add_neg] using h.symm

/-- The univariate step in Draft 26's specialization argument. A primitive
normalized polynomial whose roots are all torsion has Mahler measure one. -/
theorem M_eq_one_of_torsion_roots {P : ℤ[X]} (hP : P.IsPrimitive) (hP0 : P.coeff 0 ≠ 0)
    (htorsion : ∀ z : ℂ, aeval z P = 0 → IsOfFinOrder z) : M P = 1 := by
  revert hP hP0 htorsion
  induction P using (measure Polynomial.natDegree).wf.induction with
  | h P ih =>
    intro hprim hP0 htorsion
    by_cases hdeg : P.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hunit := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim (P.coeff 0)
        (hC ▸ dvd_refl P)
      rw [hC, M, Polynomial.map_C, Polynomial.mahlerMeasure_const]
      rcases Int.isUnit_eq_one_or hunit with he | he <;> simp [he]
    · have hPne : P ≠ 0 := by
        intro h
        exact hP0 (by simp [h])
      have hPdeg : (P.map (Int.castRingHom ℂ)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, degree_eq_natDegree hPne]
        exact_mod_cast hdeg
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hPdeg
      have hzeval : aeval z P = 0 := by
        simpa only [IsRoot, eval_map, aeval_def, algebraMap_int_eq] using hz
      obtain ⟨k, hk, hzk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htorsion z hzeval)
      obtain ⟨n, hn, hroot⟩ := IsPrimitiveRoot.exists_pos hzk hk.ne'
      have hdvd : cyclotomic n ℤ ∣ P := by
        rw [cyclotomic_eq_minpoly hroot hn]
        exact minpoly.isIntegrallyClosed_dvd (hroot.isIntegral hn) hzeval
      obtain ⟨Q, hQ⟩ := hdvd
      have hQne : Q ≠ 0 := fun hz => hPne (by simp [hQ, hz])
      have hQ0 : Q.coeff 0 ≠ 0 := fun hz => hP0 (by rw [hQ, mul_coeff_zero, hz, mul_zero])
      have hQdeg : Q.natDegree < P.natDegree := by
        have hcyc : 0 < (cyclotomic n ℤ).natDegree := by
          rw [natDegree_cyclotomic]
          exact Nat.totient_pos.mpr hn
        rw [hQ, natDegree_mul (cyclotomic_ne_zero n ℤ) hQne]
        omega
      have hQM : M Q = 1 := ih Q hQdeg (Polynomial.isPrimitive_of_dvd hprim
        (by rw [hQ]; exact dvd_mul_left _ _)) hQ0 (fun w hw => htorsion w (by
          rw [hQ, map_mul, hw, mul_zero]))
      rw [hQ, M_mul, hQM, mul_one]
      exact Polynomial.cyclotomic_mahlerMeasure_eq_one n

end Manuscript.D26
