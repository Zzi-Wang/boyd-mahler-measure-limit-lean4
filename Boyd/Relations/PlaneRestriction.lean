module

public import Boyd.Relations.Resultants
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

open Finset Polynomial
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

open Manuscript.D23

/-- The map on exponents for the one-parameter torus with weight `a`. -/
def exponentHom {q : ℕ} (a : Index q) : Index q →+ ℤ where
  toFun v := dotZ v a
  map_zero' := by simp only [dotZ, ofLex_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  map_add' u v := by simp only [dotZ, ofLex_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem exponentHom_of_basis {q : ℕ} (a : Index q) (i : Fin q) :
    exponentHom a (toLex (Pi.single i 1)) = ofLex a i := by
  classical
  change (∑ j : Fin q, (Pi.single i (1 : ℤ) : Fin q → ℤ) j * ofLex a j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Substitute a weight into a Laurent polynomial and evaluate at a field unit. -/
def evalMonomialSpecialization {K : Type*} [Field K] {q : ℕ} (a : Index q) (z : Kˣ)
    (P : Laurent (Index q)) : K :=
  LaurentPolynomial.eval₂ (Int.castRingHom K) z (AddMonoidAlgebra.mapDomain (exponentHom a) P)

theorem evalMonomialSpecialization_eq_sum {K : Type*} [Field K] {q : ℕ}
    (P : Laurent (Index q)) (a : Index q) (z : Kˣ) :
    evalMonomialSpecialization a z P =
      ∑ v ∈ P.coeff.support, (P.coeff v : K) * (z : K) ^ dotZ v a := by
  let f := (LaurentPolynomial.eval₂ (Int.castRingHom K) z).comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ (exponentHom a))
  change f P = _
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  change LaurentPolynomial.eval₂ (Int.castRingHom K) z
    (AddMonoidAlgebra.mapDomain (exponentHom a) (AddMonoidAlgebra.single v (P.coeff v))) = _
  rw [AddMonoidAlgebra.mapDomain_single, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- A change of exponent directions composes with the corresponding monomial
parametrization on field points. -/
private theorem zpow_dotZ_two_directions {K : Type*} [Field K] {q : ℕ}
    (z : Kˣ) (v e₁ e₂ : Index q) (α β : ℤ) :
    (z : K) ^ dotZ v (α • e₁ + β • e₂) =
      ((z : K) ^ α) ^ dotZ v e₁ * ((z : K) ^ β) ^ dotZ v e₂ := by
  have h : dotZ v (α • e₁ + β • e₂) = α * dotZ v e₁ + β * dotZ v e₂ := by
    change (∑ i : Fin q, ofLex v i * (α * ofLex e₁ i + β * ofLex e₂ i)) =
      α * (∑ i : Fin q, ofLex v i * ofLex e₁ i) + β * (∑ i : Fin q, ofLex v i * ofLex e₂ i)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [h, zpow_add₀ z.ne_zero, zpow_mul, zpow_mul]

/-- A bound for the `ℓ¹` lengths of the exponents in a fixed Laurent polynomial. -/
def exponentLengthBound {q : ℕ} (P : Laurent (Index q)) : ℕ :=
  P.coeff.support.sup fun v => ∑ i : Fin q, (ofLex v i).natAbs

theorem abs_dotZ_le_of_mem_support {q : ℕ} {P : Laurent (Index q)} {v : Index q}
    (hv : v ∈ P.coeff.support) (e : Index q) :
    |dotZ v e| ≤ (exponentLengthBound P : ℤ) * (maxAbs e : ℤ) := by
  have hei (i : Fin q) : |ofLex e i| ≤ (maxAbs e : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.le_sup (f := fun j : Fin q => (ofLex e j).natAbs) (Finset.mem_univ i)
  calc
    |dotZ v e| ≤ ∑ i : Fin q, |ofLex v i * ofLex e i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin q, |ofLex v i| * (maxAbs e : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hei i) (abs_nonneg _)
    _ ≤ (exponentLengthBound P : ℤ) * (maxAbs e : ℤ) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
      simp only [← Int.natCast_natAbs, ← Nat.cast_sum, Nat.cast_le]
      exact Finset.le_sup (f := fun u => ∑ i : Fin q, (ofLex u i).natAbs) hv

def planeShift {q : ℕ} (P : Laurent (Index q)) (e : Index q) : ℕ :=
  exponentLengthBound P * maxAbs e

/-- Restrict along the two monomial directions and clear negative exponents.
The outer variable is the one corresponding to the second direction. -/
def planePolynomial {q : ℕ} (P : Laurent (Index q)) (e₁ e₂ : Index q) : ℚ[X][X] :=
  ∑ v ∈ P.coeff.support,
    monomial (dotZ v e₂ + (planeShift P e₂ : ℤ)).toNat
      (monomial (dotZ v e₁ + (planeShift P e₁ : ℤ)).toNat (P.coeff v : ℚ))

private theorem planeExponent_nonneg {q : ℕ} {P : Laurent (Index q)} {v : Index q}
    (hv : v ∈ P.coeff.support) (e : Index q) : 0 ≤ dotZ v e + (planeShift P e : ℤ) := by
  have h := (abs_le.mp (abs_dotZ_le_of_mem_support hv e)).1
  simp only [planeShift, Nat.cast_mul]
  linarith only [h]

private theorem planeExponent_le {q : ℕ} {P : Laurent (Index q)} {v : Index q}
    (hv : v ∈ P.coeff.support) (e : Index q) :
    (dotZ v e + (planeShift P e : ℤ)).toNat ≤ 2 * planeShift P e := by
  have h := (abs_le.mp (abs_dotZ_le_of_mem_support hv e)).2
  have hi : (dotZ v e + (planeShift P e : ℤ)) ≤ (2 * planeShift P e : ℕ) := by
    simp only [planeShift, Nat.cast_mul, Nat.cast_ofNat]
    have h' := add_le_add_right h ((exponentLengthBound P : ℤ) * (maxAbs e : ℤ))
    linarith only [h']
  exact Int.toNat_le.mpr hi

/-- The degree in each variable is bounded linearly by the size of the
corresponding lattice direction. -/
theorem planePolynomial_bidegree {q : ℕ} (P : Laurent (Index q)) (e₁ e₂ : Index q) :
    (planePolynomial P e₁ e₂).natDegree ≤ 2 * planeShift P e₂ ∧
    ∀ k, ((planePolynomial P e₁ e₂).coeff k).natDegree ≤ 2 * planeShift P e₁ := by
  classical
  constructor
  · unfold planePolynomial
    exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun v hv =>
      (Polynomial.natDegree_monomial_le _).trans (planeExponent_le hv e₂))
  · intro k
    rw [planePolynomial, Polynomial.finsetSum_coeff]
    apply (Polynomial.natDegree_sum_le _ _).trans
    apply Finset.sup_le
    intro v hv
    dsimp only [Function.comp_apply]
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact (Polynomial.natDegree_monomial_le _).trans (planeExponent_le hv e₁)
    · simp

private theorem pow_planeExponent {K : Type*} [Field K] {q : ℕ}
    {P : Laurent (Index q)} {v : Index q} (hv : v ∈ P.coeff.support)
    (e : Index q) {x : K} (hx : x ≠ 0) :
    x ^ (dotZ v e + (planeShift P e : ℤ)).toNat =
      x ^ dotZ v e * x ^ planeShift P e := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (planeExponent_nonneg hv e), zpow_add₀ hx, zpow_natCast]

/-- Evaluation after restricting to the two-dimensional torus. Clearing the
negative exponents contributes a nonzero monomial factor on the torus. -/
theorem planePolynomial_eval {K : Type*} [Field K] [Algebra ℚ K]
    {q : ℕ} (P : Laurent (Index q)) (e₁ e₂ : Index q) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ((planePolynomial P e₁ e₂).map (mapRingHom (algebraMap ℚ K))).evalEval x y =
      (x ^ planeShift P e₁ * y ^ planeShift P e₂) *
        ∑ v ∈ P.coeff.support, (P.coeff v : K) * x ^ dotZ v e₁ * y ^ dotZ v e₂ := by
  classical
  rw [← Polynomial.eval₂_eval₂RingHom_apply]
  change eval₂RingHom (eval₂RingHom (algebraMap ℚ K) x) y (planePolynomial P e₁ e₂) = _
  rw [planePolynomial, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [coe_eval₂RingHom, eval₂_monomial]
  rw [pow_planeExponent hv e₁ hx, pow_planeExponent hv e₂ hy]
  simp only [map_intCast]
  ring

/-- A zero of the one-parameter specialization gives a zero in the
two-dimensional section used for the degree bound, and conversely. -/
theorem planePolynomial_zero_iff {K : Type*} [Field K] [Algebra ℚ K]
    {q : ℕ} (P : Laurent (Index q)) (e₁ e₂ : Index q) (α β : ℤ) (z : Kˣ) :
    ((planePolynomial P e₁ e₂).map (mapRingHom (algebraMap ℚ K))).evalEval
      ((z : K) ^ α) ((z : K) ^ β) = 0 ↔
      evalMonomialSpecialization (α • e₁ + β • e₂) z P = 0 := by
  have hα : (z : K) ^ α ≠ 0 := zpow_ne_zero _ z.ne_zero
  have hβ : (z : K) ^ β ≠ 0 := zpow_ne_zero _ z.ne_zero
  rw [planePolynomial_eval P e₁ e₂ hα hβ, evalMonomialSpecialization_eq_sum]
  rw [mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hβ))]
  have hs : (∑ v ∈ P.coeff.support, (P.coeff v : K) *
      ((z : K) ^ α) ^ dotZ v e₁ * ((z : K) ^ β) ^ dotZ v e₂) =
      ∑ v ∈ P.coeff.support, (P.coeff v : K) * (z : K) ^ dotZ v (α • e₁ + β • e₂) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [zpow_dotZ_two_directions, mul_assoc]
  rw [hs]

end Manuscript.D26
