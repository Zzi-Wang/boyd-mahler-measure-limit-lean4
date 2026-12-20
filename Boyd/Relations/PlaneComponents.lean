module

public import Boyd.Relations.ConjugatePoints
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

open Polynomial
open scoped Polynomial nonZeroDivisors

noncomputable section
namespace Manuscript.D26

theorem isRelPrime_fraction_map_of_isRelPrime {R : Type} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {f g : R[X]}
    (hf : f ≠ 0) (hfg : IsRelPrime f g) :
    IsRelPrime (f.map (algebraMap R (FractionRing R)))
      (g.map (algebraMap R (FractionRing R))) := by
  let F := FractionRing R
  let i : R →+* F := algebraMap R F
  intro d hdf hdg
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hdf
    exact hf ((Polynomial.map_eq_zero_iff (IsFractionRing.injective R F)).mp hdf)
  let D : R[X] := IsLocalization.integerNormalization R⁰ d
  let p := D.primPart
  have hp : p.IsPrimitive := isPrimitive_primPart _
  obtain ⟨c, hc, hD⟩ := IsLocalization.integerNormalization_spec R⁰ d
  have hc0 : i c ≠ 0 :=
    (map_ne_zero_iff i (IsFractionRing.injective R F)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have hscale : C (i D.content) * p.map i = C (i c) * d := by
    have he : D.map i = C (i c) * d := by
      simpa only [D, Algebra.smul_def, Polynomial.algebraMap_apply] using hD
    calc
      _ = (C D.content * p).map i := by rw [Polynomial.map_mul, Polynomial.map_C]
      _ = D.map i := congrArg (Polynomial.map i) D.eq_C_content_mul_primPart.symm
      _ = _ := he
  have hp_dvd : p.map i ∣ d := by
    apply ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)).dvd_mul_left).mp
    rw [← hscale]
    exact dvd_mul_left _ _
  have hu : IsUnit p := hfg
    (hp.dvd_of_fraction_map_dvd_fraction_map (hp_dvd.trans hdf))
    (hp.dvd_of_fraction_map_dvd_fraction_map (hp_dvd.trans hdg))
  exact isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0 hu

private theorem vertical_line_excluded {f g : ℚ[X][X]} (hf : f ≠ 0)
    (hfg : IsRelPrime f g) (x : ℂ) :
    (f.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom x) ≠ 0 ∨
      (g.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom x) ≠ 0 := by
  by_contra hn
  push Not at hn
  have allCoeffs (p : ℚ[X][X])
      (hp : (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom x) = 0) (k : ℕ) :
      aeval x (p.coeff k) = 0 := by
    have h := congrArg (fun w : ℂ[X] => w.coeff k) hp
    simpa only [Polynomial.coeff_map, coe_evalRingHom, coe_mapRingHom, eval_map, aeval_def,
      Polynomial.coeff_zero] using h
  have hfx := allCoeffs f hn.1
  have hgx := allCoeffs g hn.2
  have hAlg : IsAlgebraic ℚ x :=
    ⟨f.coeff f.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hf, hfx _⟩
  have hd (p : ℚ[X][X]) (hpx : ∀ k, aeval x (p.coeff k) = 0) :
      C (minpoly ℚ x) ∣ p :=
    (C_dvd_iff_dvd_coeff _ _).mpr (fun k => minpoly.dvd ℚ x (hpx k))
  have hu := hfg (hd f hfx) (hd g hgx)
  exact (minpoly.irreducible hAlg.isIntegral).not_isUnit (isUnit_C.mp hu)

/-- For two coprime rational bivariate equations the Sylvester resultant is
nonzero, and their common zero set has no vertical component over `ℂ`. -/
theorem coprime_bivariate_resultant {f g : ℚ[X][X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : IsRelPrime f g) :
    let fC := f.map (mapRingHom (algebraMap ℚ ℂ))
    let gC := g.map (mapRingHom (algebraMap ℚ ℂ))
    polyResultant fC gC f.natDegree g.natDegree ≠ 0 ∧
      (∀ x : ℂ, fC.map (evalRingHom x) ≠ 0 ∨ gC.map (evalRingHom x) ≠ 0) := by
  intro fC gC
  have hr := polyResultant_ne_zero_of_isRelPrime_frac hf hg
    (isRelPrime_fraction_map_of_isRelPrime hf hfg)
  refine ⟨?_, vertical_line_excluded hf hfg⟩
  dsimp only [fC, gC]
  rw [← polyResultant_map (mapRingHom (algebraMap ℚ ℂ))]
  exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hr

private theorem coeff_coeff_swap {R : Type*} [CommSemiring R] (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial, Finsupp.single_apply]
      split_ifs <;> simp_all

private theorem natDegree_swap_le_iff {R : Type*} [CommSemiring R] {p : R[X][X]} {d : ℕ} :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ i, (p.coeff i).natDegree ≤ d := by
  constructor
  · intro h i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [← coeff_coeff_swap p j i, coeff_eq_zero_of_natDegree_lt (h.trans_lt hj), coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hj), coeff_zero]

/-- A divisor has degree no larger than the dividend in each variable. -/
theorem bidegree_le_of_dvd {f g : ℚ[X][X]} (hg : g ≠ 0) (h : f ∣ g) :
    f.natDegree ≤ g.natDegree ∧
      ∀ d : ℕ, (∀ k, (g.coeff k).natDegree ≤ d) → ∀ k, (f.coeff k).natDegree ≤ d := by
  refine ⟨Polynomial.natDegree_le_of_dvd h hg, fun d hd => ?_⟩
  apply natDegree_swap_le_iff.mp
  exact (Polynomial.natDegree_le_of_dvd (map_dvd Bivariate.swap h)
    ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)).trans
    (natDegree_swap_le_iff.mpr hd)

private theorem map_bidegree_le (f : ℚ[X][X]) {m d : ℕ}
    (hm : f.natDegree ≤ m) (hd : ∀ k, (f.coeff k).natDegree ≤ d) :
    let fC := f.map (mapRingHom (algebraMap ℚ ℂ))
    fC.natDegree ≤ m ∧ ∀ k, (fC.coeff k).natDegree ≤ d := by
  intro fC
  refine ⟨Polynomial.natDegree_map_le.trans hm, fun k => ?_⟩
  dsimp only [fC]
  rw [Polynomial.coeff_map]
  exact Polynomial.natDegree_map_le.trans (hd k)

/-- The Bézout degree bound at a common zero away from the common components.
Divide out the rational common factor before counting conjugates. This also
applies when clearing negative exponents introduces shared coordinate axes. -/
theorem finrank_le_bivariate_bezout_off_common_components
    {K : Type} [Field K] [NumberField K] {ξ : K}
    (hξ : ξ ≠ 0) (hgen : IntermediateField.adjoin ℚ ({ξ} : Set K) = ⊤)
    {a b : ℤ} (hab : IsCoprime a b) {f g : ℚ[X][X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : (f.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ a) (ξ ^ b) = 0)
    (hg : (g.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ a) (ξ ^ b) = 0)
    (hoff : ∀ d, d ∣ f → d ∣ g →
      (d.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ a) (ξ ^ b) ≠ 0)
    {m n d₁ d₂ : ℕ} (hfm : f.natDegree ≤ m) (hgn : g.natDegree ≤ n)
    (hfc : ∀ k, (f.coeff k).natDegree ≤ d₁) (hgc : ∀ k, (g.coeff k).natDegree ≤ d₂) :
    Module.finrank ℚ K ≤ n * d₁ + m * d₂ := by
  obtain ⟨f', g', d, hcop, hdf, hdg⟩ := UniqueFactorizationMonoid.exists_reduced_factors f hf0 g
  have hd_ne := hoff d ⟨f', hdf.symm⟩ ⟨g', hdg.symm⟩
  let ev := (evalEvalRingHom (ξ ^ a) (ξ ^ b)).comp (mapRingHom (mapRingHom (algebraMap ℚ K)))
  have ev_zero {p p' : ℚ[X][X]} (hp : d * p' = p) (hz : ev p = 0) : ev p' = 0 := by
    rw [← hp, map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hd_ne
  have hf'0 : f' ≠ 0 := fun h => hf0 (by rw [← hdf, h, mul_zero])
  have hg'0 : g' ≠ 0 := fun h => hg0 (by rw [← hdg, h, mul_zero])
  obtain ⟨hfm', hfc'⟩ := bidegree_le_of_dvd hf0 (show f' ∣ f by rw [← hdf]; exact dvd_mul_left _ _)
  obtain ⟨hgn', hgc'⟩ := bidegree_le_of_dvd hg0 (show g' ∣ g by rw [← hdg]; exact dvd_mul_left _ _)
  obtain ⟨hr, hv⟩ := coprime_bivariate_resultant hf'0 hg'0 hcop
  obtain ⟨hfmC, hfcC⟩ := map_bidegree_le f' le_rfl (hfc' d₁ hfc)
  obtain ⟨hgnC, hgcC⟩ := map_bidegree_le g' le_rfl (hgc' d₂ hgc)
  have hle := finrank_le_bivariate_bezout hξ hgen hab f' g' (ev_zero hdf hf) (ev_zero hdg hg)
    f'.natDegree g'.natDegree d₁ d₂ hfmC hgnC hfcC hgcC hr hv
  exact hle.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (hgn'.trans hgn))
    (Nat.mul_le_mul_right _ (hfm'.trans hfm)))

end Manuscript.D26
