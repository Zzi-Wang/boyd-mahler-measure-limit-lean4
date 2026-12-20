module

public import Boyd.Relations.PrimitiveReduction

@[expose] public section

open Polynomial
open scoped Polynomial nonZeroDivisors

noncomputable section
namespace Manuscript.D26
open Manuscript.D23

private theorem primitive_equation {z : ℂ} (hz : IsIntegral ℚ z) :
    ∃ p : ℤ[X], aeval z p = 0 ∧ ∀ f : ℤ[X], aeval z f = 0 → p ∣ f := by
  let M := minpoly ℚ z
  let D := IsLocalization.integerNormalization ℤ⁰ M
  let p := D.primPart
  have hp : p.IsPrimitive := isPrimitive_primPart _
  obtain ⟨c, hc, hD⟩ := IsLocalization.integerNormalization_spec ℤ⁰ M
  have hc0 : (algebraMap ℤ ℚ) c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have he : D.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ c) * M := by
    simpa only [D, Algebra.smul_def, Polynomial.algebraMap_apply] using hD
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at he
    exact mul_ne_zero (C_ne_zero.mpr hc0) (minpoly.ne_zero hz) he.symm
  have hv (f : ℤ[X]) : aeval z f = aeval z (f.map (algebraMap ℤ ℚ)) :=
    aeval_eq_aeval_map (RingHom.ext_int _ _) _ _
  have hDz : aeval z D = 0 := by
    rw [hv, he, map_mul, show aeval z M = 0 from minpoly.aeval ℚ z, mul_zero]
  refine ⟨p, ?_, ?_⟩
  · rw [D.eq_C_content_mul_primPart, map_mul, aeval_C] at hDz
    exact (mul_eq_zero.mp hDz).resolve_left ((map_ne_zero_iff _ (algebraMap ℤ ℂ).injective_int).mpr
      (mt content_eq_zero_iff.mp hD0))
  · intro f hf
    rw [hv] at hf
    apply hp.dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
    apply dvd_trans _ (minpoly.dvd ℚ z hf)
    apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)).dvd_mul_left.mp
    have hdiv : p ∣ D := ⟨C D.content, D.eq_C_content_mul_primPart.trans (mul_comm _ _)⟩
    exact (hp.dvd_iff_fraction_map_dvd_fraction_map ℚ).mp hdiv |>.trans (dvd_of_eq he)

private theorem no_common_laurent_root {P Q : LaurentPolynomial ℤ}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hc : IsRelPrime P Q) (z : ℂˣ)
    (hP : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z P = 0)
    (hQ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z Q = 0) : False := by
  obtain ⟨f, n, hf, rfl⟩ := normalize_laurent hp
  obtain ⟨g, k, _, rfl⟩ := normalize_laurent hq
  rw [map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent] at hP hQ
  have hfz : aeval (z : ℂ) f = 0 := (mul_eq_zero.mp hP).resolve_right (z ^ n).ne_zero
  have hgz : aeval (z : ℂ) g = 0 := (mul_eq_zero.mp hQ).resolve_right (z ^ k).ne_zero
  have ha : IsAlgebraic ℚ (z : ℂ) := by
    refine ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff
      (algebraMap ℤ ℚ).injective_int).mpr (fun h => hf (by simp [h])), ?_⟩
    rwa [← aeval_eq_aeval_map (φ := algebraMap ℤ ℚ) (RingHom.ext_int _ _) f (z : ℂ)]
  obtain ⟨p, hz, hd⟩ := primitive_equation ha.isIntegral
  have hu := hc (dvd_mul_of_dvd_left (map_dvd toLaurent (hd f hfz)) _)
    (dvd_mul_of_dvd_left (map_dvd toLaurent (hd g hgz)) _)
  apply (hu.map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z)).ne_zero
  rw [LaurentPolynomial.eval₂_toLaurent]
  exact hz

theorem pairRelations_zero (P Q : Laurent (Index 0)) (hp : P ≠ 0) : PairRelations P Q := by
  have he : P = AddMonoidAlgebra.single 0 (P.coeff 0) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    rw [Subsingleton.elim v 0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hn : P.coeff 0 ≠ 0 := fun h => hp (he.trans (AddMonoidAlgebra.single_eq_zero.mpr h))
  refine ⟨∅, by simp, fun ψ z _ h _ => ?_⟩
  rw [he, AddMonoidAlgebra.mapDomain_single, map_zero, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.T_zero, mul_one, LaurentPolynomial.eval₂_C] at h
  exact (hn ((Int.castRingHom ℂ).injective_int (h.trans (map_zero _).symm))).elim

theorem pairRelations_one (P Q : Laurent (Index 1)) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hc : IsRelPrime P Q) : PairRelations P Q := by
  let e : Index 1 ≃+ ℤ :=
    { toFun := fun v => ofLex v 0
      invFun := fun n => toLex fun _ => n
      left_inv := by
        intro v
        apply ofLex.injective
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let E := AddMonoidAlgebra.domCongr ℤ ℤ e
  have hcop : IsRelPrime (E P) (E Q) := by
    intro d hd hd'
    have hu := hc (by simpa using map_dvd E.symm hd) (by simpa using map_dvd E.symm hd')
    simpa using hu.map E
  refine ⟨∅, by simp, fun ψ z _ hP hQ => ?_⟩
  let n := ψ (e.symm 1)
  have hscale (v : Index 1) : ψ v = n * e v := by
    have h : v = e v • e.symm 1 := by
      apply e.injective
      rw [map_zsmul, e.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_one]
    conv_lhs => rw [h, map_zsmul]
    rw [zsmul_eq_mul, Int.cast_id, mul_comm]
  have hev (F : Laurent (Index 1)) :
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (z ^ n) (E F) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (AddMonoidAlgebra.mapDomain ψ F) := by
    change LaurentPolynomial.eval₂ _ _ (E F) =
      LaurentPolynomial.eval₂ _ _ (AddMonoidAlgebra.mapDomainRingHom ℤ ψ F)
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single v c =>
      change LaurentPolynomial.eval₂ _ _ (AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single v c)) =
        LaurentPolynomial.eval₂ _ _ (AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single v c))
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, hscale, zpow_mul]
  exact (no_common_laurent_root ((map_ne_zero_iff _ E.injective).mpr hp)
    ((map_ne_zero_iff _ E.injective).mpr hq) hcop (z ^ n)
    ((hev P).trans hP) ((hev Q).trans hQ)).elim

end Manuscript.D26
