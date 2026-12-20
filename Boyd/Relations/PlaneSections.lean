module

public import Boyd.Relations.IsolatedPoints
public import Boyd.Heights.TorusPoints

@[expose] public section

open Polynomial
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

open Manuscript.D23

/-- In the untranslated one-parameter case of Bombieri–Masser–Zannier,
large primitive exponents give either a translate in the common zero set or
a common factor in a two-dimensional section through the point. This combines
the sparse height upper bound, lattice reduction, and the comparison of
height with the degree of an isolated point. -/
theorem large_exponent_section_or_translate {q : ℕ} (hq : 3 ≤ q)
    (P Q : Laurent (Index q)) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (ξ : Kˣ) (a : Index q),
      ¬ IsOfFinOrder (ξ : K) →
      IntermediateField.adjoin ℚ ({(ξ : K)} : Set K) = ⊤ →
      (∀ d : ℤ, (∀ i : Fin q, d ∣ ofLex a i) → IsUnit d) →
      Set.InjOn (exponentHom a) P.coeff.support → Set.InjOn (exponentHom a) Q.coeff.support →
      evalMonomialSpecialization a ξ P = 0 → evalMonomialSpecialization a ξ Q = 0 →
      C < (maxAbs a : ℝ) →
      (∃ b : Index q, b ≠ 0 ∧ ∀ t : Kˣ,
        (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 ∧
        (∑ v ∈ Q.coeff.support, (Q.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0) ∨
      ∃ (e₁ e₂ : Index q) (α β : ℤ) (d : ℚ[X][X]),
        a = α • e₁ + β • e₂ ∧ IsCoprime α β ∧ 0 < gramDetZ e₁ e₂ ∧
        (maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) ≤
          5 * (q : ℝ) * (maxAbs a : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) ∧
        d ∣ planePolynomial P e₁ e₂ ∧ d ∣ planePolynomial Q e₁ e₂ ∧
        (d.map (mapRingHom (algebraMap ℚ K))).evalEval ((ξ : K) ^ α) ((ξ : K) ^ β) = 0 := by
  obtain ⟨H, hH, hh⟩ := height_bound_or_translated_common_zeros P Q
  obtain ⟨C, hC⟩ := large_exponent_has_common_plane_factor hq P Q hH
  refine ⟨C, fun K _ _ ξ a hnt hgen hprim hPi hQi hP hQ hlarge => ?_⟩
  rcases hh K ξ a hPi hQi hP hQ with hheight | htranslate
  · exact Or.inr (hC K ξ a ξ.ne_zero hnt hgen hprim hheight
      (by simpa only [Units.mk0_val] using hP)
      (by simpa only [Units.mk0_val] using hQ) hlarge)
  · exact Or.inl htranslate

end Manuscript.D26
