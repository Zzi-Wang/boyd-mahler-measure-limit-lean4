module

public import Boyd.Specialization.ReducedPairs
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

open Polynomial
open scoped Polynomial

noncomputable section
namespace FirstLimit

private theorem not_dvd_X_of_eligible {P : ℤ[X]} (hP : eligible P) :
    ¬ P ∣ X := by
  intro h
  have ha := hP.1.associated_of_dvd (prime_X : Prime (X : ℤ[X])).irreducible h
  exact hP.2.1 (X_dvd_iff.mp ha.dvd')

private theorem toLaurent_dvd_iff_of_eligible {P : ℤ[X]} (hP : eligible P) (Q : ℤ[X]) :
    toLaurent P ∣ toLaurent Q ↔ P ∣ Q := by
  let localization := IsLocalization.toLocalizationMap
    (Submonoid.powers (X : ℤ[X])) (LaurentPolynomial ℤ)
  change localization P ∣ localization Q ↔ P ∣ Q
  constructor
  · intro hd
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := localization.map_dvd_map.mp hd
    exact (hP.1.prime.dvd_or_dvd hn).resolve_left
      (fun h => not_dvd_X_of_eligible hP (hP.1.prime.dvd_of_dvd_pow h))
  · exact map_dvd localization

/-- The image of an eligible polynomial remains irreducible after inverting the variable. -/
theorem eligible_toLaurent_irreducible {P : ℤ[X]} (hP : eligible P) :
    Irreducible (toLaurent P) := by
  let localization := IsLocalization.toLocalizationMap
    (Submonoid.powers (X : ℤ[X])) (LaurentPolynomial ℤ)
  have hunit : ¬ IsUnit (toLaurent P) := by
    intro h
    have hd : toLaurent P ∣ toLaurent (1 : ℤ[X]) := by
      rw [map_one]
      exact isUnit_iff_dvd_one.mp h
    exact hP.1.not_isUnit (isUnit_iff_dvd_one.mpr ((toLaurent_dvd_iff_of_eligible hP 1).mp hd))
  exact (localization.map_prime hP.1.prime
    (Polynomial.toLaurent_ne_zero.mpr hP.1.ne_zero) hunit).irreducible

/-- The univariate inputs of Draft 27 belong to the Laurent class of Draft 26. -/
theorem eligible_toLaurent_relPrime {P : ℤ[X]} (hP : eligible P) :
    IsRelPrime (toLaurent P) (Sparse.invert (toLaurent P)) := by
  rw [(eligible_toLaurent_irreducible hP).isRelPrime_iff_not_dvd]
  intro hd
  have hreverse : P ∣ P.reverse := (toLaurent_dvd_iff_of_eligible hP _).mp (by
    rw [Sparse.reverse_laurent]
    exact dvd_mul_of_dvd_left hd _)
  obtain ⟨Q, hQ⟩ := hreverse
  have hdegree : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (.inr hP.2.1),
      Nat.sub_zero]
  have hrevne : P.reverse ≠ 0 := by
    rw [Ne, Polynomial.reverse_eq_zero]
    exact hP.1.ne_zero
  have hQne : Q ≠ 0 := fun h => hrevne (by simp [hQ, h])
  have hQdeg : Q.natDegree = 0 := by
    rw [hQ, Polynomial.natDegree_mul hP.1.ne_zero hQne] at hdegree
    omega
  obtain ⟨a, ha⟩ : ∃ a : ℤ, P.reverse = C a * P :=
    ⟨Q.coeff 0, by rw [hQ, mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero hQdeg]⟩
  have htwice : P.reverse.reverse = P := by
    ext i
    rw [Polynomial.coeff_reverse, hdegree, Polynomial.coeff_reverse, Polynomial.revAt_invol]
  have hfactor : P = C (a * a) * P := by
    calc
      P = P.reverse.reverse := htwice.symm
      _ = (C a * P).reverse := congrArg Polynomial.reverse ha
      _ = C (a * a) * P := by
        rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, ha, ← mul_assoc, ← map_mul]
  have haa : a * a = 1 := by
    have he : C (a * a) = (1 : ℤ[X]) :=
      mul_right_cancel₀ hP.1.ne_zero (hfactor.symm.trans (one_mul P).symm)
    simpa using congrArg (fun p : ℤ[X] => p.coeff 0) he
  rcases Int.isUnit_eq_one_or (isUnit_iff_exists_inv.mpr ⟨a, haa⟩) with h | h
  · exact hP.2.2.1 (by simpa [h] using ha)
  · exact hP.2.2.2 (by simpa [h] using ha)

/-- Multiplying the inverted Laurent polynomial by its normalizing power of the
variable preserves coprimality. -/
theorem eligible_toLaurent_relPrime_reverse {P : ℤ[X]} (hP : eligible P) :
    IsRelPrime (toLaurent P) (toLaurent P.reverse) := by
  rw [Sparse.reverse_laurent]
  intro d hd hd'
  exact eligible_toLaurent_relPrime hP hd
    ((LaurentPolynomial.isUnit_T (P.natDegree : ℤ)).dvd_mul_right.mp hd')

end FirstLimit
