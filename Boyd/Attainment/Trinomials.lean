module

public import Boyd.Specialization.BoydLawton
public import Boyd.Specialization.TorsionRoots
public import Boyd.LowerBound.Smyth
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Polynomial Filter Set Topology Real MeasureTheory Finset
open scoped Polynomial ComplexConjugate
noncomputable section
namespace FirstLimit
open Manuscript.D23 Manuscript.D26

/-- The trinomial `X^n + X + 1` in `ℤ[X]`. -/
def trinom (n : ℕ) : ℤ[X] := X ^ n + X + 1

private theorem trinom_irreducible_aux {n : ℕ} (hn3 : n % 3 ≠ 2) (z : ℂ) :
    ¬(z ^ n + z + 1 = 0 ∧ z ^ n + z ^ (n - 1) + 1 = 0) := by
  rintro ⟨h1, h2⟩
  have hsub : z ^ (n - 1) = z := by linear_combination h2 - h1
  have hn_ge : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at h1 h2
    have : z = -2 := by linear_combination h1
    rw [this] at h2; norm_num at h2
  have hzn : z ^ n = z ^ 2 := by
    calc
      z ^ n = z ^ (n - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hn_ge]
      _ = z * z := by rw [hsub]
      _ = z ^ 2 := by ring
  have hquad : z ^ 2 + z + 1 = 0 := by linear_combination h1 - hzn
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hquad
  have hmod : z ^ n = z ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hz3, one_pow, one_mul]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 3
  · simp only [pow_zero] at hmod
    have hz2 : z = -2 := by linear_combination h1 - hmod
    rw [hz2] at hz3; norm_num at hz3
  · simp only [pow_one] at hmod
    have hz2 : 2 * z = -1 := by linear_combination h1 - hmod
    have h8 : (2 * z) ^ 3 = 8 := by linear_combination 8 * hz3
    rw [hz2] at h8; norm_num at h8
  · exact hn3 rfl

private theorem trinom_eq_trinomial (n : ℕ) :
    trinom n = Polynomial.trinomial 0 1 n 1 1 1 := by
  simp only [trinom, Polynomial.trinomial, C_1, one_mul, pow_zero, pow_one]
  ring

private theorem trinom_reverse {n : ℕ} (hn : 1 < n) :
    (trinom n).reverse = X ^ n + X ^ (n - 1) + 1 := by
  rw [trinom_eq_trinomial]
  have hm := Polynomial.trinomial_mirror (u := (1 : ℤ)) (v := 1) (w := 1)
    zero_lt_one hn one_ne_zero one_ne_zero
  rw [Polynomial.mirror, Polynomial.trinomial_natTrailingDegree zero_lt_one hn one_ne_zero,
    pow_zero, mul_one, Nat.add_zero] at hm
  rw [hm]
  simp only [Polynomial.trinomial, C_1, one_mul, pow_zero]
  ring

private theorem trinom_factor_nonreciprocal {n : ℕ} (hn : 3 ≤ n) (hn3 : n % 3 ≠ 2)
    {F : ℤ[X]} (hdvd : F ∣ trinom n) (hnotunit : ¬ IsUnit F) :
    F.coeff 0 ≠ 0 ∧ F.reverse ≠ F ∧ F.reverse ≠ -F := by
  have hm : (trinom n).Monic := by
    rw [trinom_eq_trinomial]
    exact Polynomial.trinomial_monic zero_lt_one (by omega)
  obtain ⟨G, hG⟩ := hdvd
  have hF0 : F.coeff 0 ≠ 0 := by
    intro h
    have hc : (trinom n).coeff 0 = 1 := by
      rw [trinom, coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by omega : 0 ≠ n),
        coeff_X_zero, coeff_one]
      norm_num
    rw [hG, mul_coeff_zero, h, zero_mul] at hc
    norm_num at hc
  have hFn : F ≠ 0 := by
    intro hz
    exact hF0 (by simp [hz])
  have hdeg : F.natDegree ≠ 0 := by
    intro h
    have hu := hm.isUnit_leadingCoeff_of_dvd (show F ∣ trinom n from ⟨G, hG⟩)
    have he := Polynomial.eq_C_of_natDegree_eq_zero h
    rw [he, leadingCoeff_C] at hu
    exact hnotunit (he.symm ▸ hu.map C)
  have hdegC : (F.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, degree_eq_natDegree hFn]
    exact_mod_cast hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdegC
  have hFz : aeval z F = 0 := by
    simpa only [IsRoot, eval_map, aeval_def, algebraMap_int_eq] using hz
  have htz : aeval z (trinom n) = 0 := by rw [hG, map_mul, hFz, zero_mul]
  have hnorev : aeval z F.reverse ≠ 0 := by
    intro hrz
    have htrz : aeval z (trinom n).reverse = 0 := by
      rw [hG, reverse_mul_of_domain, map_mul, hrz, zero_mul]
    rw [trinom_reverse (by omega)] at htrz
    have hs : z ^ n + z + 1 = 0 := by simpa [trinom] using htz
    have hr : z ^ n + z ^ (n - 1) + 1 = 0 := by simpa using htrz
    exact trinom_irreducible_aux hn3 z ⟨hs, hr⟩
  exact ⟨hF0, fun h => hnorev (by rwa [h]), fun h => hnorev (by rw [h, map_neg, hFz, neg_zero])⟩

private theorem trinom_M_lt {n : ℕ} (hn : 3 ≤ n) : M (trinom n) < (449 : ℝ) / 258 := by
  have hmap : (trinom n).map (Int.castRingHom ℂ) = Polynomial.trinomial 0 1 n 1 1 1 := by
    rw [trinom_eq_trinomial]
    simp [Polynomial.trinomial]
  let T : ℂ[X] := Polynomial.trinomial 0 1 n 1 1 1
  have hs : T.support = {0, 1, n} :=
    Polynomial.trinomial_support zero_lt_one (by omega) one_ne_zero one_ne_zero one_ne_zero
  have hsum : ∑ i ∈ T.support, ‖T.coeff i‖ ^ 2 = 3 := by
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    simp only [T, Polynomial.trinomial, C_1, one_mul, pow_zero, pow_one, coeff_add,
      coeff_one, coeff_X, coeff_X_pow, ite_eq_right (by omega : 0 ≠ n),
      ite_eq_right (by omega : 1 ≠ n), ite_eq_right (by omega : n ≠ 0),
      ite_eq_right (by omega : n ≠ 1)]
    norm_num
  unfold M
  rw [hmap]
  calc
    T.mahlerMeasure ≤ √3 := by
      rw [← hsum]
      exact Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff T
    _ < (449 : ℝ) / 258 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [Real.sqrt_nonneg 3]

/-- Draft 27's irreducibility argument on a subsequence with no cyclotomic
factors. Subtraction rules out common roots with the reverse, and the Smyth
bound rules out a product of two nonunit factors. -/
theorem trinom_eligible {n : ℕ} (hn : 3 ≤ n) (hn3 : n % 3 ≠ 2) : eligible (trinom n) := by
  have hnonunit : ¬ IsUnit (trinom n) := by
    intro h
    have hdeg : (trinom n).natDegree = n := by
      rw [trinom_eq_trinomial]
      exact Polynomial.trinomial_natDegree zero_lt_one (by omega) one_ne_zero
    have := natDegree_eq_zero_of_isUnit h
    omega
  refine ⟨⟨hnonunit, ?_⟩, trinom_factor_nonreciprocal hn hn3 dvd_rfl hnonunit⟩
  intro A B hAB
  by_contra h
  push Not at h
  obtain ⟨hA0, hApos, hAneg⟩ := trinom_factor_nonreciprocal hn hn3
    (show A ∣ trinom n from ⟨B, hAB⟩) h.1
  obtain ⟨hB0, hBpos, hBneg⟩ := trinom_factor_nonreciprocal hn hn3
    (show B ∣ trinom n by rw [hAB]; exact dvd_mul_left _ _) h.2
  have hMA := smyth_univariate_sq hA0 hApos hAneg
  have hMB := smyth_univariate_sq hB0 hBpos hBneg
  have htr := trinom_M_lt hn
  rw [hAB, Manuscript.D26.M_mul] at htr
  have hprod := mul_le_mul hMA hMB (by norm_num) (sq_nonneg (M A))
  rw [← mul_pow] at hprod
  have hAB0 : 0 ≤ M A * M B :=
    mul_nonneg (Polynomial.mahlerMeasure_nonneg _) (Polynomial.mahlerMeasure_nonneg _)
  exact (not_le_of_gt (pow_lt_pow_left₀ htr hAB0 (by decide : 2 ≠ 0)))
    (by simpa only [pow_two (449 / 258 : ℝ)] using hprod)

/-- Two-variable polynomial `1 + x + y` on `Index 2`. -/
private def polyXY : Laurent (Index 2) :=
  AddMonoidAlgebra.single (0 : Index 2) 1 +
    AddMonoidAlgebra.single (toLex ![1, 0]) 1 +
    AddMonoidAlgebra.single (toLex ![0, 1]) 1

private theorem polyXY_ne_zero : polyXY ≠ 0 := by
  intro hz
  have hc := congrArg (fun P : Laurent (Index 2) => P.coeff 0) hz
  have h01 : (0 : Index 2) ≠ toLex ![1, 0] := by
    intro h
    have := congrArg (fun v : Index 2 => ofLex v 0) h
    simp only [ofLex_zero, Pi.zero_apply, ofLex_toLex, Matrix.cons_val_zero] at this
    norm_num at this
  have h02 : (0 : Index 2) ≠ toLex ![0, 1] := by
    intro h
    have := congrArg (fun v : Index 2 => ofLex v 1) h
    simp only [ofLex_zero, Pi.zero_apply, ofLex_toLex, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    norm_num at this
  simp [polyXY, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, h01.symm, h02.symm] at hc

private theorem torusEval_polyXY (x : Torus 2) :
    torusEval polyXY x = 1 + (AddCircle.toCircle (x 0) : ℂ) + (AddCircle.toCircle (x 1) : ℂ) := by
  have hsingle : ∀ v : Index 2, torusEval (AddMonoidAlgebra.single v 1) x = charF v x := fun v => by
    unfold torusEval
    rw [_root_.sum_apply]
    have hsupp : (AddMonoidAlgebra.single v (1 : ℤ)).coeff.support = {v} := by
      ext u; simp [AddMonoidAlgebra.coeff_single]
    rw [hsupp, Finset.sum_singleton]
    simp [AddMonoidAlgebra.coeff_single]
  have hadd : ∀ P Q : Laurent (Index 2), torusEval (P + Q) x = torusEval P x + torusEval Q x := by
    intro P Q
    rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_add]
  rw [polyXY, hadd, hadd, hsingle, hsingle, hsingle, char_zero]
  have hc0 : charF (toLex ![1, 0]) x = (AddCircle.toCircle (x 0) : ℂ) := by
    change ∏ j : Fin 2, (AddCircle.fourier (![(1 : ℤ), 0] j) (x j) : ℂ) = _
    rw [Fin.prod_univ_two]
    simp [AddCircle.fourier_apply, AddCircle.toCircle_zero]
  have hc1 : charF (toLex ![0, 1]) x = (AddCircle.toCircle (x 1) : ℂ) := by
    change ∏ j : Fin 2, (AddCircle.fourier (![(0 : ℤ), 1] j) (x j) : ℂ) = _
    rw [Fin.prod_univ_two]
    simp [AddCircle.fourier_apply, AddCircle.toCircle_zero]
  rw [hc0, hc1]

private theorem circleAverage_eq_unitCircle (f : ℂ → ℝ) :
    circleAverage f 0 1 = ∫ t : UnitAddCircle, f (AddCircle.toCircle t : ℂ) := by
  rw [circleAverage_def, smul_eq_mul]
  let g (θ : ℝ) : ℝ := f (circleMap 0 1 θ)
  have hsub := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1)
    (c := 2 * π) (by positivity)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ = _
  rw [← hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcircle : ∀ x : ℝ, g (2 * π * x) = f (AddCircle.toCircle (x : UnitAddCircle) : ℂ) := by
    intro x
    dsimp only [g]
    congr 1
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    congr 1; push_cast; ring
  simp_rw [hcircle]
  change ∫ x in Set.Ioc (0 : ℝ) 1, f (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
    ∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t : ℂ) ∂AddCircle.haarAddCircle
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have h := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
    (fun t : UnitAddCircle => f (AddCircle.toCircle t : ℂ))
  rwa [zero_add] at h

private theorem logMeasure_polyXY : logMeasure polyXY = Real.log rho := by
  have hint := (log_integrable polyXY_ne_zero).1
  rw [logMeasure]
  let e : Torus 2 ≃ᵐ UnitAddCircle × UnitAddCircle := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e (volume : Measure (Torus 2)) (volume.prod volume) :=
    volume_preserving_finTwoArrow UnitAddCircle
  let g (p : UnitAddCircle × UnitAddCircle) : ℝ :=
    Real.log ‖1 + (AddCircle.toCircle p.1 : ℂ) + (AddCircle.toCircle p.2 : ℂ)‖
  have hcomp : ∀ x : Torus 2, Real.log ‖torusEval polyXY x‖ = g (e x) := fun x => by
    simp only [g, e, MeasurableEquiv.finTwoArrow_apply, torusEval_polyXY]
  simp_rw [hcomp]
  rw [hmp.integral_comp e.measurableEmbedding]
  have hint_prod : Integrable g (volume.prod volume) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    change Integrable (fun x : Torus 2 => g (e x)) volume
    simpa only [← hcomp] using hint
  rw [integral_prod _ hint_prod]
  have hinner : ∀ u : UnitAddCircle,
      (∫ v : UnitAddCircle, g (u, v)) = posLog ‖1 + (AddCircle.toCircle u : ℂ)‖ := fun u => by
    dsimp only [g]
    rw [← circleAverage_eq_unitCircle (fun y : ℂ => Real.log ‖1 + (AddCircle.toCircle u : ℂ) + y‖)]
    simpa only [logMahlerMeasure_def, eval_add, eval_X, eval_C, add_comm (1 + (AddCircle.toCircle u : ℂ))]
      using logMahlerMeasure_X_add_C (1 + (AddCircle.toCircle u : ℂ))
  simp_rw [hinner]
  rw [← circleAverage_eq_unitCircle (fun x : ℂ => posLog ‖1 + x‖), rho_jensen, Real.log_exp]

/-- Convergence `M (X^(6*(k+1)) + X + 1) → rho` via Boyd–Lawton. -/
theorem trinom_tendsto_rho :
    Tendsto (fun k : ℕ => M (trinom (6 * (k + 1)))) atTop (𝓝 rho) := by
  let ψ (k : ℕ) : Index 2 →+ ℤ :=
    { toFun := fun v => ofLex v 0 + (6 * (k + 1) : ℤ) * ofLex v 1
      map_zero' := by simp only [ofLex_zero, Pi.zero_apply, mul_zero, add_zero]
      map_add' := fun u v => by simp only [ofLex_add, Pi.add_apply]; ring }
  have hav : ∀ v : Index 2, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0 := by
    intro v hv
    by_cases h1 : ofLex v 1 = 0
    · have h0 : ofLex v 0 ≠ 0 := by
        intro h0; apply hv; apply ofLex.injective; ext i
        have hzero : ∀ j : Fin 2, (ofLex (0 : Index 2)) j = 0 := fun _ => rfl
        rw [hzero]
        fin_cases i
        · exact h0
        · exact h1
      exact Eventually.of_forall fun k => by
        change ofLex v 0 + (6 * (k + 1) : ℤ) * ofLex v 1 ≠ 0
        rw [h1, mul_zero, add_zero]; exact h0
    · filter_upwards [eventually_gt_atTop (ofLex v 0).natAbs] with k hk
      intro hz
      have hmul : (6 * (k + 1) : ℤ) * ofLex v 1 = -(ofLex v 0) := by
        change ofLex v 0 + (6 * (k + 1) : ℤ) * ofLex v 1 = 0 at hz
        linarith
      have habs := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_neg] at habs
      have hpos : 1 ≤ (ofLex v 1).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h1)
      have h6 : 6 * (k + 1) = (6 * (k + 1) : ℤ).natAbs := by omega
      nlinarith
  have hmatch : ∀ᶠ k in atTop, AddMonoidAlgebra.mapDomain (ψ k) polyXY =
      Polynomial.toLaurent (trinom (6 * (k + 1))) * LaurentPolynomial.T 0 := by
    refine Eventually.of_forall fun k => ?_
    rw [LaurentPolynomial.T_zero, mul_one]
    have hmap : AddMonoidAlgebra.mapDomain (ψ k) polyXY =
        AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1 +
          AddMonoidAlgebra.single (6 * (k + 1) : ℤ) 1 := by
      unfold polyXY
      rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.mapDomain_single]
      have h0 : ψ k 0 = 0 := map_zero _
      have h1 : ψ k (toLex ![1, 0]) = 1 := by
        change ofLex (toLex ![(1 : ℤ), 0]) 0 + (6 * (k + 1) : ℤ) * ofLex (toLex ![(1 : ℤ), 0]) 1 = 1
        simp
      have h2 : ψ k (toLex ![0, 1]) = 6 * (k + 1) := by
        change ofLex (toLex ![(0 : ℤ), 1]) 0 + (6 * (k + 1) : ℤ) * ofLex (toLex ![(0 : ℤ), 1]) 1 = _
        simp
      rw [h0, h1, h2]
    rw [hmap]
    unfold trinom
    rw [map_add, map_add, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X, map_one]
    have hs : ∀ m : ℤ, AddMonoidAlgebra.single m (1 : ℤ) = LaurentPolynomial.T m := fun m => rfl
    rw [hs, hs, hs, LaurentPolynomial.T_zero]
    push_cast
    ring
  have hbl := boyd_lawton_poly polyXY_ne_zero hav hmatch
  rw [logMeasure_polyXY, Real.exp_log (by unfold rho; exact exp_pos _)] at hbl
  exact hbl

-- ============================================================================
-- Section 2: Real Fourier 3-step integration by parts proving M(X^(6k)+X+1) > rho
-- ============================================================================

/-- One-shot 3-step integration by parts via the Fundamental Theorem of Calculus. -/
private theorem ibp3 {a b ω : ℝ} (hω : ω ≠ 0) {f f1 f2 f3 : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f1 x) x)
    (hf2 : ∀ x ∈ Set.uIcc a b, HasDerivAt f1 (f2 x) x)
    (hf3 : ∀ x ∈ Set.uIcc a b, HasDerivAt f2 (f3 x) x)
    (hf_int : IntervalIntegrable (fun x => f x * Real.cos (ω * x)) volume a b)
    (hf3_int : IntervalIntegrable (fun x => f3 x * Real.sin (ω * x)) volume a b) :
    ∫ x in a..b, f x * Real.cos (ω * x) =
      (f b * Real.sin (ω * b) / ω + f1 b * Real.cos (ω * b) / ω ^ 2 -
        f2 b * Real.sin (ω * b) / ω ^ 3) -
      (f a * Real.sin (ω * a) / ω + f1 a * Real.cos (ω * a) / ω ^ 2 -
        f2 a * Real.sin (ω * a) / ω ^ 3) +
      (∫ x in a..b, f3 x * Real.sin (ω * x)) / ω ^ 3 := by
  let G (x : ℝ) : ℝ :=
    f x * Real.sin (ω * x) / ω + f1 x * Real.cos (ω * x) / ω ^ 2 -
      f2 x * Real.sin (ω * x) / ω ^ 3
  have hG : ∀ x ∈ Set.uIcc a b,
      HasDerivAt G (f x * Real.cos (ω * x) - f3 x * Real.sin (ω * x) / ω ^ 3) x := by
    intro x hx
    have hmul : HasDerivAt (fun t : ℝ => ω * t) ω x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
      (Real.hasDerivAt_sin (ω * x)).comp x hmul
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
      (Real.hasDerivAt_cos (ω * x)).comp x hmul
    have d1 : HasDerivAt (fun t : ℝ => f t * Real.sin (ω * t) / ω)
        ((f1 x * Real.sin (ω * x) + f x * (Real.cos (ω * x) * ω)) / ω) x :=
      ((hf1 x hx).mul hsin).div_const ω
    have d2 : HasDerivAt (fun t : ℝ => f1 t * Real.cos (ω * t) / ω ^ 2)
        ((f2 x * Real.cos (ω * x) + f1 x * (-Real.sin (ω * x) * ω)) / ω ^ 2) x :=
      ((hf2 x hx).mul hcos).div_const (ω ^ 2)
    have d3 : HasDerivAt (fun t : ℝ => f2 t * Real.sin (ω * t) / ω ^ 3)
        ((f3 x * Real.sin (ω * x) + f2 x * (Real.cos (ω * x) * ω)) / ω ^ 3) x :=
      ((hf3 x hx).mul hsin).div_const (ω ^ 3)
    have hall := (d1.add d2).sub d3
    convert hall using 1
    field_simp [hω]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (hf_int.sub (hf3_int.div_const (ω ^ 3)))
  rw [intervalIntegral.integral_sub hf_int (hf3_int.div_const (ω ^ 3)),
    intervalIntegral.integral_div] at hftc
  linarith only [hftc]

private def fNeg (l : ℕ) (θ : ℝ) : ℝ := ((2 * Real.cos θ) ^ l)⁻¹
private def fNeg1 (l : ℕ) (θ : ℝ) : ℝ := (l : ℝ) * Real.tan θ * fNeg l θ
private def fNeg2 (l : ℕ) (θ : ℝ) : ℝ :=
  ((l : ℝ) ^ 2 * Real.tan θ ^ 2 + (l : ℝ) / Real.cos θ ^ 2) * fNeg l θ
private def fNeg3 (l : ℕ) (θ : ℝ) : ℝ :=
  ((l : ℝ) ^ 3 * Real.tan θ ^ 3 + (3 * (l : ℝ) ^ 2 + 2 * (l : ℝ)) * Real.tan θ / Real.cos θ ^ 2) *
    fNeg l θ

private theorem cos_pos_on_Icc_pi_div_3 {θ : ℝ} (hθ : θ ∈ Set.uIcc (0 : ℝ) (π / 3)) :
    0 < Real.cos θ := by
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 3)] at hθ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos, hθ.2]⟩

private theorem hasDerivAt_fNeg (l : ℕ) {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    HasDerivAt (fNeg l) (fNeg1 l θ) θ := by
  have h2c : (2 * Real.cos θ) ^ l ≠ 0 := pow_ne_zero l (mul_ne_zero two_ne_zero hc)
  have hpow : HasDerivAt (fun t : ℝ => (2 * Real.cos t) ^ l)
      ((l : ℝ) * (2 * Real.cos θ) ^ (l - 1) * (2 * -Real.sin θ)) θ :=
    ((Real.hasDerivAt_cos θ).const_mul 2).pow l
  have hinv := hpow.inv h2c
  change HasDerivAt (fun t : ℝ => ((2 * Real.cos t) ^ l)⁻¹) (fNeg1 l θ) θ
  convert hinv using 1
  unfold fNeg1 fNeg
  rw [Real.tan_eq_sin_div_cos]
  cases l with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hc, pow_ne_zero m (mul_ne_zero two_ne_zero hc)]

private theorem hasDerivAt_fNeg1 (l : ℕ) {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    HasDerivAt (fNeg1 l) (fNeg2 l θ) θ := by
  have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hc
  have hmul := ((htan.const_mul (l : ℝ)).mul (hasDerivAt_fNeg l hc))
  change HasDerivAt (fun t : ℝ => (l : ℝ) * Real.tan t * fNeg l t) (fNeg2 l θ) θ
  convert hmul using 1
  unfold fNeg2 fNeg1
  ring

private theorem hasDerivAt_fNeg2 (l : ℕ) {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    HasDerivAt (fNeg2 l) (fNeg3 l θ) θ := by
  have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hc
  have ht2 : HasDerivAt (fun t : ℝ => Real.tan t ^ 2) (2 * Real.tan θ * (1 / Real.cos θ ^ 2)) θ := by
    have h := htan.mul htan
    simp_rw [← pow_two] at h
    convert h using 1; ring
  have hc2 : HasDerivAt (fun t : ℝ => (Real.cos t ^ 2)⁻¹)
      (-(2 * Real.cos θ * (-Real.sin θ)) / (Real.cos θ ^ 2) ^ 2) θ := by
    have hp : HasDerivAt (fun t : ℝ => Real.cos t ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
      have h := (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)
      simp_rw [← pow_two] at h
      convert h using 1; ring
    exact hp.inv (pow_ne_zero 2 hc)
  have hcoeff : HasDerivAt (fun t : ℝ => (l : ℝ) ^ 2 * Real.tan t ^ 2 + (l : ℝ) / Real.cos t ^ 2)
      ((l : ℝ) ^ 2 * (2 * Real.tan θ * (1 / Real.cos θ ^ 2)) +
        (l : ℝ) * (-(2 * Real.cos θ * (-Real.sin θ)) / (Real.cos θ ^ 2) ^ 2)) θ := by
    have h1 := (ht2.const_mul ((l : ℝ) ^ 2)).add (hc2.const_mul (l : ℝ))
    have hfun : (fun t : ℝ => (l : ℝ) ^ 2 * Real.tan t ^ 2 + (l : ℝ) / Real.cos t ^ 2) =
        fun t => (l : ℝ) ^ 2 * Real.tan t ^ 2 + (l : ℝ) * (Real.cos t ^ 2)⁻¹ := by
      funext t; rw [div_eq_mul_inv]
    rw [hfun]; exact h1
  have hall := hcoeff.mul (hasDerivAt_fNeg l hc)
  change HasDerivAt (fun t : ℝ => ((l : ℝ) ^ 2 * Real.tan t ^ 2 + (l : ℝ) / Real.cos t ^ 2) * fNeg l t)
    (fNeg3 l θ) θ
  convert hall using 1
  unfold fNeg3 fNeg1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  ring

private def fPos (l : ℕ) (θ : ℝ) : ℝ := (2 * Real.cos θ) ^ l
private def fPos1 (l : ℕ) (θ : ℝ) : ℝ :=
  if l = 0 then 0 else -2 * (l : ℝ) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1)
private def fPos2 (l : ℕ) (θ : ℝ) : ℝ :=
  (if l ≤ 1 then 0 else 4 * (l : ℝ) * ((l : ℝ) - 1) * Real.sin θ ^ 2 * (2 * Real.cos θ) ^ (l - 2)) -
    (l : ℝ) * (2 * Real.cos θ) ^ l
private def fPos3 (l : ℕ) (θ : ℝ) : ℝ :=
  (if l ≤ 2 then 0 else
    -8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) * Real.sin θ ^ 3 * (2 * Real.cos θ) ^ (l - 3)) +
    2 * (l : ℝ) * (3 * (l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1)

private theorem hasDerivAt_fPos (l : ℕ) (θ : ℝ) : HasDerivAt (fPos l) (fPos1 l θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_mul 2).pow l
  change HasDerivAt (fun t : ℝ => (2 * Real.cos t) ^ l) (fPos1 l θ) θ
  convert h using 1
  unfold fPos1
  cases l with
  | zero => simp
  | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring

private theorem hasDerivAt_fPos1 (l : ℕ) (θ : ℝ) : HasDerivAt (fPos1 l) (fPos2 l θ) θ := by
  cases l with
  | zero =>
    have hf1 : fPos1 0 = fun _ => 0 := by funext t; simp [fPos1]
    rw [hf1]
    simpa [fPos2] using hasDerivAt_const θ (0 : ℝ)
  | succ m =>
    have hf1 : fPos1 (m + 1) = fun t => -2 * ((m + 1 : ℕ) : ℝ) * Real.sin t * (2 * Real.cos t) ^ m := by
      funext t; simp [fPos1]
    rw [hf1]
    have d1 : HasDerivAt (fun t => -2 * ((m + 1 : ℕ) : ℝ) * Real.sin t)
        (-2 * ((m + 1 : ℕ) : ℝ) * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul _
    have d2 : HasDerivAt (fun t => (2 * Real.cos t) ^ m)
        ((m : ℝ) * (2 * Real.cos θ) ^ (m - 1) * (2 * -Real.sin θ)) θ :=
      ((Real.hasDerivAt_cos θ).const_mul 2).pow m
    have hall := d1.mul d2
    convert hall using 1
    unfold fPos2
    cases m with
    | zero => simp
    | succ k =>
      have hle : ¬(k + 2 ≤ 1) := by omega
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      push_cast; ring

private theorem hasDerivAt_fPos2 (l : ℕ) (θ : ℝ) : HasDerivAt (fPos2 l) (fPos3 l θ) θ := by
  cases l with
  | zero =>
    have hf2 : fPos2 0 = fun _ => 0 := by funext t; simp [fPos2]
    rw [hf2]
    simpa [fPos3] using hasDerivAt_const θ (0 : ℝ)
  | succ m =>
    cases m with
    | zero =>
      have hf2 : fPos2 1 = fun t => -(2 * Real.cos t) := by funext t; simp [fPos2]
      rw [hf2]
      have h := ((Real.hasDerivAt_cos θ).const_mul 2).neg
      convert h using 1
      unfold fPos3
      have hle : (1 : ℕ) ≤ 2 := by omega
      simp only [hle, ↓reduceIte, Nat.sub_self, pow_zero]
      ring
    | succ k =>
      have hf2 : fPos2 (k + 2) = fun t =>
          4 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Real.sin t ^ 2 * (2 * Real.cos t) ^ k -
            ((k + 2 : ℕ) : ℝ) * (2 * Real.cos t) ^ (k + 2) := by
        funext t
        have hle : ¬(k + 2 ≤ 1) := by omega
        simp only [fPos2, hle, ↓reduceIte, Nat.add_sub_cancel]
      rw [hf2]
      have ds2 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
        simp_rw [← pow_two] at h
        convert h using 1; ring
      have dc1 : HasDerivAt (fun t : ℝ => (2 * Real.cos t) ^ k)
          ((k : ℝ) * (2 * Real.cos θ) ^ (k - 1) * (2 * -Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).const_mul 2).pow k
      have dc2 : HasDerivAt (fun t : ℝ => (2 * Real.cos t) ^ (k + 2))
          (((k + 2 : ℕ) : ℝ) * (2 * Real.cos θ) ^ (k + 1) * (2 * -Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).const_mul 2).pow (k + 2)
      have hterm1 := (ds2.const_mul (4 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))).mul dc1
      have hterm2 := dc2.const_mul ((k + 2 : ℕ) : ℝ)
      have hall := hterm1.sub hterm2
      convert hall using 1
      unfold fPos3
      cases k with
      | zero =>
        have hle : (2 : ℕ) ≤ 2 := le_rfl
        simp only [hle, ↓reduceIte, Nat.cast_zero, Nat.add_sub_cancel,
          pow_zero, mul_zero, zero_mul, add_zero]
        ring
      | succ j =>
        have hle : ¬(j + 3 ≤ 2) := by omega
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        push_cast; ring

/-- Key bound on the Fourier integral pair `I₁(l, N) + I₂(l, N)` for odd `N` with `N % 6 = 5`. -/
private theorem fourier_pair_bound {l N : ℕ} (hl : 1 ≤ l) (hN : 1 ≤ N)
    (hNodd : N % 2 = 1) (hN6 : N % 6 = 5) :
    |(∫ θ in (0 : ℝ)..(π / 3), (2 * Real.cos θ)⁻¹ ^ l * Real.cos ((l * N : ℝ) * θ)) +
      (∫ θ in (π / 3)..(π / 2), (2 * Real.cos θ) ^ l * Real.cos ((l * N : ℝ) * θ)) -
      2 * √3 * Real.cos ((l : ℝ) * π / 3) / ((l : ℝ) * (N : ℝ) ^ 2)| ≤
      25 / ((l : ℝ) * (N : ℝ) ^ 3) := by
  set ω : ℝ := (l : ℝ) * (N : ℝ)
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hωpos : 0 < ω := mul_pos hlpos hNpos
  have hωne : ω ≠ 0 := hωpos.ne'
  have hfNeg_eq : ∀ θ, (2 * Real.cos θ)⁻¹ ^ l = fNeg l θ := fun θ => by
    unfold fNeg; rw [inv_pow]
  simp_rw [hfNeg_eq]
  change |(∫ θ in (0 : ℝ)..(π / 3), fNeg l θ * Real.cos (ω * θ)) +
      (∫ θ in (π / 3)..(π / 2), fPos l θ * Real.cos (ω * θ)) -
      2 * √3 * Real.cos ((l : ℝ) * π / 3) / ((l : ℝ) * (N : ℝ) ^ 2)| ≤
      25 / ((l : ℝ) * (N : ℝ) ^ 3)
  have hcont1 : ContinuousOn (fun θ => fNeg l θ * Real.cos (ω * θ)) (Set.uIcc 0 (π / 3)) := by
    refine ContinuousOn.mul ?_ (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    intro θ hθ
    exact ((continuousAt_const.mul Real.continuous_cos.continuousAt).pow l).inv₀
      (pow_ne_zero l (mul_ne_zero two_ne_zero (cos_pos_on_Icc_pi_div_3 hθ).ne')) |>.continuousWithinAt
  have hcont_f3 : ContinuousOn (fNeg3 l) (Set.uIcc 0 (π / 3)) := by
    intro θ hθ
    have hc := (cos_pos_on_Icc_pi_div_3 hθ).ne'
    have htan : ContinuousAt Real.tan θ := Real.continuousAt_tan.mpr hc
    have hfn : ContinuousAt (fNeg l) θ :=
      ((continuousAt_const.mul Real.continuous_cos.continuousAt).pow l).inv₀
        (pow_ne_zero l (mul_ne_zero two_ne_zero hc))
    have hc2 : ContinuousAt (fun t => Real.cos t ^ 2) θ := Real.continuous_cos.continuousAt.pow 2
    exact (((continuousAt_const.mul (htan.pow 3)).add
      ((continuousAt_const.mul htan).div hc2 (pow_ne_zero 2 hc))).mul hfn).continuousWithinAt
  have hcont1_3 : ContinuousOn (fun θ => fNeg3 l θ * Real.sin (ω * θ)) (Set.uIcc 0 (π / 3)) :=
    hcont_f3.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hibp1 := ibp3 hωne (a := (0 : ℝ)) (b := π / 3)
    (fun θ hθ => hasDerivAt_fNeg l (cos_pos_on_Icc_pi_div_3 hθ).ne')
    (fun θ hθ => hasDerivAt_fNeg1 l (cos_pos_on_Icc_pi_div_3 hθ).ne')
    (fun θ hθ => hasDerivAt_fNeg2 l (cos_pos_on_Icc_pi_div_3 hθ).ne')
    hcont1.intervalIntegrable hcont1_3.intervalIntegrable
  have hcont2 : Continuous (fun θ => fPos l θ * Real.cos (ω * θ)) :=
    ((continuous_const.mul Real.continuous_cos).pow l).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_p3 : Continuous (fPos3 l) := by
    by_cases hle2 : l ≤ 2
    · have heq : fPos3 l = fun θ => 2 * (l : ℝ) * (3 * (l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1) := by
        funext θ; simp [fPos3, hle2]
      rw [heq]
      exact (continuous_const.mul Real.continuous_sin).mul ((continuous_const.mul Real.continuous_cos).pow _)
    · have heq : fPos3 l = fun θ =>
          -8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) * Real.sin θ ^ 3 * (2 * Real.cos θ) ^ (l - 3) +
            2 * (l : ℝ) * (3 * (l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1) := by
        funext θ; simp [fPos3, hle2]
      rw [heq]
      exact ((continuous_const.mul (Real.continuous_sin.pow 3)).mul
          ((continuous_const.mul Real.continuous_cos).pow _)).add
        ((continuous_const.mul Real.continuous_sin).mul ((continuous_const.mul Real.continuous_cos).pow _))
  have hcont2_3 : Continuous (fun θ => fPos3 l θ * Real.sin (ω * θ)) :=
    hcont_p3.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hibp2 := ibp3 hωne (a := π / 3) (b := π / 2)
    (fun θ _ => hasDerivAt_fPos l θ)
    (fun θ _ => hasDerivAt_fPos1 l θ)
    (fun θ _ => hasDerivAt_fPos2 l θ)
    (hcont2.intervalIntegrable (π / 3) (π / 2)) (hcont2_3.intervalIntegrable (π / 3) (π / 2))
  have hcos3 : Real.cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin3 : Real.sin (π / 3) = √3 / 2 := Real.sin_pi_div_three
  have htan3 : Real.tan (π / 3) = √3 := Real.tan_pi_div_three
  have h2c3 : 2 * Real.cos (π / 3) = 1 := by rw [hcos3]; norm_num
  have hcos2 : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
  have hb0 : fNeg l 0 * Real.sin (ω * 0) / ω + fNeg1 l 0 * Real.cos (ω * 0) / ω ^ 2 -
      fNeg2 l 0 * Real.sin (ω * 0) / ω ^ 3 = 0 := by
    simp [fNeg1]
  have hb2 : fPos l (π / 2) * Real.sin (ω * (π / 2)) / ω +
      fPos1 l (π / 2) * Real.cos (ω * (π / 2)) / ω ^ 2 -
      fPos2 l (π / 2) * Real.sin (ω * (π / 2)) / ω ^ 3 = 0 := by
    have ht1 : fPos l (π / 2) = 0 := by
      unfold fPos; rw [hcos2, mul_zero, zero_pow (by omega)]
    have ht2 : fPos1 l (π / 2) * Real.cos (ω * (π / 2)) = 0 := by
      rcases Nat.eq_or_lt_of_le hl with rfl | hl2
      · have hcosN : Real.cos ((1 : ℝ) * (N : ℝ) * (π / 2)) = 0 := by
          obtain ⟨q, hq⟩ : ∃ q : ℕ, N = 2 * q + 1 := ⟨N / 2, by omega⟩
          rw [hq]; push_cast
          have : (1 : ℝ) * (2 * (q : ℝ) + 1) * (π / 2) = (q : ℝ) * π + π / 2 := by ring
          rw [this, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
        dsimp only [ω]; rw [Nat.cast_one, hcosN, mul_zero]
      · unfold fPos1
        rw [ite_eq_right (by omega : l ≠ 0), hcos2, mul_zero, zero_pow (by omega), mul_zero, zero_mul]
    have ht3 : fPos2 l (π / 2) * Real.sin (ω * (π / 2)) = 0 := by
      by_cases hl2 : l = 2
      · subst hl2
        have hsin2N : Real.sin ((2 : ℝ) * (N : ℝ) * (π / 2)) = 0 := by
          have : (2 : ℝ) * (N : ℝ) * (π / 2) = (N : ℝ) * π := by ring
          rw [this, Real.sin_nat_mul_pi]
        dsimp only [ω]; rw [Nat.cast_ofNat, hsin2N, mul_zero]
      · rcases Nat.eq_or_lt_of_le hl with rfl | hgt1
        · unfold fPos2; simp [hcos2]
        · have hl3 : 3 ≤ l := by omega
          unfold fPos2
          rw [ite_eq_right (by omega : ¬l ≤ 1), hcos2, mul_zero, zero_pow (by omega),
            zero_pow (by omega)]
          ring
    rw [ht1, zero_mul, zero_div, ht2, zero_div, ht3, zero_div]; ring
  have hfNeg_3 : fNeg l (π / 3) = 1 := by unfold fNeg; rw [h2c3, one_pow, inv_one]
  have hfPos_3 : fPos l (π / 3) = 1 := by unfold fPos; rw [h2c3, one_pow]
  have hfNeg1_3 : fNeg1 l (π / 3) = (l : ℝ) * √3 := by
    unfold fNeg1; rw [htan3, hfNeg_3, mul_one]
  have hfPos1_3 : fPos1 l (π / 3) = -((l : ℝ) * √3) := by
    unfold fPos1; rw [ite_eq_right (by omega : l ≠ 0), hsin3, h2c3, one_pow, mul_one]; ring
  have hfNeg2_3 : fNeg2 l (π / 3) = 3 * (l : ℝ) ^ 2 + 4 * (l : ℝ) := by
    unfold fNeg2; rw [htan3, hcos3, hfNeg_3, mul_one, Real.sq_sqrt (by norm_num)]; ring
  have hfPos2_3 : |fPos2 l (π / 3)| ≤ 3 * (l : ℝ) ^ 2 + (l : ℝ) := by
    unfold fPos2
    rw [hsin3, h2c3, one_pow, one_pow, mul_one, mul_one]
    have hsq3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq3]
    split_ifs with hle
    · rw [zero_sub, abs_neg, abs_of_pos hlpos]; nlinarith only [hlpos]
    · have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 ≤ l)
      have h1 : 4 * (l : ℝ) * ((l : ℝ) - 1) * (3 / 4) - (l : ℝ) = 3 * (l : ℝ) ^ 2 - 4 * (l : ℝ) := by ring
      rw [h1, abs_le]
      constructor <;> nlinarith only [hl2]
  have hcos_mod : Real.cos (ω * (π / 3)) = Real.cos ((l : ℝ) * π / 3) := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, N = 6 * q + 5 := ⟨N / 6, by omega⟩
    dsimp only [ω]; rw [hq]; push_cast
    have harg : (l : ℝ) * (6 * (q : ℝ) + 5) * (π / 3) =
        -((l : ℝ) * π / 3) + ((l * (q + 1) : ℕ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hsum_eq :
      (∫ θ in (0 : ℝ)..(π / 3), fNeg l θ * Real.cos (ω * θ)) +
      (∫ θ in (π / 3)..(π / 2), fPos l θ * Real.cos (ω * θ)) -
      2 * √3 * Real.cos ((l : ℝ) * π / 3) / ((l : ℝ) * (N : ℝ) ^ 2) =
      ((fPos2 l (π / 3) - fNeg2 l (π / 3)) * Real.sin (ω * (π / 3)) +
        (∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ * Real.sin (ω * θ)) +
        (∫ θ in (π / 3)..(π / 2), fPos3 l θ * Real.sin (ω * θ))) / ω ^ 3 := by
    rw [hibp1, hibp2, hb0, hb2, hfNeg_3, hfPos_3, hfNeg1_3, hfPos1_3, hcos_mod]
    dsimp only [ω]
    field_simp [hlpos.ne', hNpos.ne']
    ring
  rw [hsum_eq, abs_div, abs_of_pos (pow_pos hωpos 3)]
  have hbd_bdy : |(fPos2 l (π / 3) - fNeg2 l (π / 3)) * Real.sin (ω * (π / 3))| ≤ 11 * (l : ℝ) ^ 2 := by
    calc
      _ = |fPos2 l (π / 3) - fNeg2 l (π / 3)| * |Real.sin (ω * (π / 3))| := abs_mul _ _
      _ ≤ |fPos2 l (π / 3) - fNeg2 l (π / 3)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |fPos2 l (π / 3) - fNeg2 l (π / 3)| := mul_one _
      _ ≤ |fPos2 l (π / 3)| + |fNeg2 l (π / 3)| := abs_sub _ _
      _ ≤ (3 * (l : ℝ) ^ 2 + (l : ℝ)) + (3 * (l : ℝ) ^ 2 + 4 * (l : ℝ)) := by
        have hfn_pos : 0 < 3 * (l : ℝ) ^ 2 + 4 * (l : ℝ) := by positivity
        rw [hfNeg2_3, abs_of_pos hfn_pos]
        linarith only [hfPos2_3]
      _ ≤ 11 * (l : ℝ) ^ 2 := by
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        nlinarith only [hl1]
  have hbd_int1 : |∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ * Real.sin (ω * θ)| ≤ 7 * (l : ℝ) ^ 2 := by
    have hnn3 : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 3), 0 ≤ fNeg3 l θ := by
      intro θ hθ
      have hc : 0 < Real.cos θ := cos_pos_on_Icc_pi_div_3 (by rwa [Set.uIcc_of_le (by positivity)])
      have hs : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos, hθ.2])
      have ht : 0 ≤ Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; positivity
      have hfn : 0 ≤ fNeg l θ := by unfold fNeg; positivity
      unfold fNeg3; positivity
    have hftc1 : ∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ = fNeg2 l (π / 3) - fNeg2 l 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ => hasDerivAt_fNeg2 l (cos_pos_on_Icc_pi_div_3 hθ).ne')
        hcont_f3.intervalIntegrable
    have hle_int : |∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ * Real.sin (ω * θ)| ≤
        ∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by positivity : (0 : ℝ) ≤ π / 3) (f := fun θ => fNeg3 l θ * Real.sin (ω * θ))
      refine h1.trans ?_
      apply intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 3)
        hcont1_3.abs.intervalIntegrable hcont_f3.intervalIntegrable
      intro θ hθ
      rw [abs_mul, abs_of_nonneg (hnn3 θ hθ)]
      calc
        fNeg3 l θ * |Real.sin (ω * θ)| ≤ fNeg3 l θ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (hnn3 θ hθ)
        _ = fNeg3 l θ := mul_one _
    have hfNeg2_0 : 0 ≤ fNeg2 l 0 := by
      unfold fNeg2 fNeg; simp [Real.cos_zero, Real.tan_zero]
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith only [hle_int, hftc1, hfNeg2_3, hfNeg2_0, hl1, mul_le_mul_of_nonneg_left hl1 hlpos.le]
  have hbd_int2 : |∫ θ in (π / 3)..(π / 2), fPos3 l θ * Real.sin (ω * θ)| ≤ 7 * (l : ℝ) ^ 2 := by
    let maj (θ : ℝ) : ℝ :=
      (if l ≤ 2 then 0 else
        8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 3)) +
      2 * (l : ℝ) * (3 * (l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1)
    let anti (θ : ℝ) : ℝ :=
      (if l ≤ 2 then 0 else -4 * (l : ℝ) * ((l : ℝ) - 1) * (2 * Real.cos θ) ^ (l - 2)) -
      (3 * (l : ℝ) - 2) * (2 * Real.cos θ) ^ l
    have hanti : ∀ θ : ℝ, HasDerivAt anti (maj θ) θ := by
      intro θ
      have d2 : HasDerivAt (fun t => (3 * (l : ℝ) - 2) * (2 * Real.cos t) ^ l)
          ((3 * (l : ℝ) - 2) * ((l : ℝ) * (2 * Real.cos θ) ^ (l - 1) * (2 * -Real.sin θ))) θ :=
        (((Real.hasDerivAt_cos θ).const_mul 2).pow l).const_mul _
      by_cases hle2 : l ≤ 2
      · have hA : anti = fun t => -((3 * (l : ℝ) - 2) * (2 * Real.cos t) ^ l) := by
          funext t; simp [anti, hle2]
        rw [hA]
        convert d2.neg using 1
        simp [maj, hle2]; ring
      · have hl3 : 3 ≤ l := by omega
        have hA : anti = fun t => -4 * (l : ℝ) * ((l : ℝ) - 1) * (2 * Real.cos t) ^ (l - 2) -
            (3 * (l : ℝ) - 2) * (2 * Real.cos t) ^ l := by
          funext t; simp [anti, hle2]
        rw [hA]
        have d1 : HasDerivAt (fun t => -4 * (l : ℝ) * ((l : ℝ) - 1) * (2 * Real.cos t) ^ (l - 2))
            (-4 * (l : ℝ) * ((l : ℝ) - 1) *
              (((l - 2 : ℕ) : ℝ) * (2 * Real.cos θ) ^ (l - 2 - 1) * (2 * -Real.sin θ))) θ :=
          (((Real.hasDerivAt_cos θ).const_mul 2).pow (l - 2)).const_mul _
        convert d1.sub d2 using 1
        simp only [maj, hle2, ↓reduceIte]
        have hsub1 : l - 2 - 1 = l - 3 := by omega
        have hcast : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ l)]; norm_num
        rw [hsub1, hcast]; ring
    have hmaj_cont : Continuous maj := by
      by_cases hle2 : l ≤ 2
      · have heq : maj = fun θ => 2 * (l : ℝ) * (3 * (l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1) := by
          funext θ; simp [maj, hle2]
        rw [heq]
        exact (continuous_const.mul Real.continuous_sin).mul ((continuous_const.mul Real.continuous_cos).pow _)
      · have heq : maj = fun θ =>
            8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 3) +
              2 * (l : ℝ) * (3 * (l : ℝ) - 2) * Real.sin θ * (2 * Real.cos θ) ^ (l - 1) := by
          funext θ; simp [maj, hle2]
        rw [heq]
        exact ((continuous_const.mul Real.continuous_sin).mul
            ((continuous_const.mul Real.continuous_cos).pow _)).add
          ((continuous_const.mul Real.continuous_sin).mul ((continuous_const.mul Real.continuous_cos).pow _))
    have hpt_maj : ∀ θ ∈ Set.Icc (π / 3) (π / 2), |fPos3 l θ * Real.sin (ω * θ)| ≤ maj θ := by
      intro θ hθ
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos, hθ.1]) (by linarith [pi_pos, hθ.2])
      have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
      calc
        |fPos3 l θ * Real.sin (ω * θ)| = |fPos3 l θ| * |Real.sin (ω * θ)| := abs_mul _ _
        _ ≤ |fPos3 l θ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |fPos3 l θ| := mul_one _
        _ ≤ maj θ := by
          unfold fPos3 maj
          split_ifs with hle2
          · have h32 : 0 ≤ 3 * (l : ℝ) - 2 := by
              have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
              linarith only [hl1]
            rw [abs_of_nonneg (by positivity)]
          · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 3 ≤ l)
              have hs3 : Real.sin θ ^ 3 ≤ Real.sin θ := by
                have h2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith only [hsin_nn, hsin_le1]
                nlinarith only [hsin_nn, h2]
              have hprod_nn : 0 ≤ 8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) *
                  Real.sin θ ^ 3 * (2 * Real.cos θ) ^ (l - 3) := by
                have : 0 ≤ (l : ℝ) - 1 := by linarith only [hl3]
                have : 0 ≤ (l : ℝ) - 2 := by linarith only [hl3]
                positivity
              have heq_neg : -8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) *
                  Real.sin θ ^ 3 * (2 * Real.cos θ) ^ (l - 3) =
                -(8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) *
                  Real.sin θ ^ 3 * (2 * Real.cos θ) ^ (l - 3)) := by ring
              rw [heq_neg, abs_neg, abs_of_nonneg hprod_nn]
              have hc_nn : 0 ≤ 8 * (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) * (2 * Real.cos θ) ^ (l - 3) := by
                have : 0 ≤ (l : ℝ) - 1 := by linarith only [hl3]
                have : 0 ≤ (l : ℝ) - 2 := by linarith only [hl3]
                positivity
              nlinarith only [hs3, hc_nn]
            · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
              have h32 : 0 ≤ 3 * (l : ℝ) - 2 := by linarith only [hl1]
              rw [abs_of_nonneg (by positivity)]
    have hftc2 : ∫ θ in (π / 3)..(π / 2), maj θ = anti (π / 2) - anti (π / 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hanti θ)
        (hmaj_cont.intervalIntegrable (π / 3) (π / 2))
    have hle_int2 : |∫ θ in (π / 3)..(π / 2), fPos3 l θ * Real.sin (ω * θ)| ≤
        ∫ θ in (π / 3)..(π / 2), maj θ := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [pi_pos] : π / 3 ≤ π / 2) (f := fun θ => fPos3 l θ * Real.sin (ω * θ))
      exact h1.trans (intervalIntegral.integral_mono_on (by linarith [pi_pos] : π / 3 ≤ π / 2)
        (hcont2_3.abs.intervalIntegrable (π / 3) (π / 2)) (hmaj_cont.intervalIntegrable (π / 3) (π / 2)) hpt_maj)
    have hanti_diff : anti (π / 2) - anti (π / 3) ≤ 7 * (l : ℝ) ^ 2 := by
      unfold anti
      rw [hcos2, h2c3, mul_zero, zero_pow (by omega : l ≠ 0)]
      simp only [one_pow]
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      split_ifs with hle2
      · nlinarith only [hl1]
      · rw [zero_pow (by omega : l - 2 ≠ 0)]
        nlinarith only [hl1]
    linarith only [hle_int2, hftc2, hanti_diff]
  have hnum : |(fPos2 l (π / 3) - fNeg2 l (π / 3)) * Real.sin (ω * (π / 3)) +
      (∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ * Real.sin (ω * θ)) +
      (∫ θ in (π / 3)..(π / 2), fPos3 l θ * Real.sin (ω * θ))| ≤ 25 * (l : ℝ) ^ 2 := by
    have h1 := abs_add_le
      ((fPos2 l (π / 3) - fNeg2 l (π / 3)) * Real.sin (ω * (π / 3)) +
        ∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ * Real.sin (ω * θ))
      (∫ θ in (π / 3)..(π / 2), fPos3 l θ * Real.sin (ω * θ))
    have h2 := abs_add_le
      ((fPos2 l (π / 3) - fNeg2 l (π / 3)) * Real.sin (ω * (π / 3)))
      (∫ θ in (0 : ℝ)..(π / 3), fNeg3 l θ * Real.sin (ω * θ))
    linarith only [h1, h2, hbd_bdy, hbd_int1, hbd_int2]
  calc
    _ ≤ (25 * (l : ℝ) ^ 2) / ω ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 25 / ((l : ℝ) * (N : ℝ) ^ 3) := by
      dsimp only [ω]; field_simp [hlpos.ne', hNpos.ne']

/-- Telescoping upper bound `∑' m : ℕ, 1 / (m + 1)^2 ≤ 2`. -/
private theorem tsum_inv_sq_le_two :
    Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      if m = 0 then 1 else (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    intro m
    cases m with
    | zero => norm_num
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith only [hk1]
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      have htele : ∑ k ∈ Finset.range M,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
          1 - 1 / ((M + 1 : ℕ) : ℝ) := by
        induction M with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      calc
        ∑ m ∈ Finset.range (M + 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2
          = 1 + ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_range_succ', add_comm]
            simp only [zero_add, Nat.cast_one, one_pow, div_one]
        _ ≤ 1 + ∑ k ∈ Finset.range M,
              ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
            gcongr with k _
            simpa only [Nat.succ_ne_zero, ↓reduceIte] using hterm (k + 1)
        _ = 1 + (1 - 1 / ((M + 1 : ℕ) : ℝ)) := by rw [htele]
        _ ≤ 2 := by
            have : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
            linarith only [this]
  have hsumm : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩

/-- Lower bound `∑' m : ℕ, (-1)^m * cos ((m + 1) * π / 3) / (m + 1)^2 ≥ 1 / 2` by 3-term grouping. -/
private theorem main_series_ge_half :
    Summable (fun m : ℕ => (-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / ((m + 1 : ℕ) : ℝ) ^ 2) ∧
    (1 / 2 : ℝ) ≤ ∑' m : ℕ, (-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  let a (m : ℕ) : ℝ := (-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / ((m + 1 : ℕ) : ℝ) ^ 2
  have hsumm : Summable a := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)
      tsum_inv_sq_le_two.1 (fun m => ?_)
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
  have hsign : ∀ m : ℕ, (-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) =
      if (m + 1) % 3 = 0 then -1 else 1 / 2 := by
    intro m
    have hcos_mod : ∀ k : ℕ, (-1 : ℝ) ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * π / 3) =
        (-1 : ℝ) ^ (k % 3) * Real.cos ((((k % 3) + 1 : ℕ) : ℝ) * π / 3) := by
      intro k
      set q := k / 3
      set r := k % 3
      have hk : k = 3 * q + r := (Nat.div_add_mod k 3).symm
      rw [hk, pow_add, pow_mul]
      have harg : (((3 * q + r + 1 : ℕ) : ℝ) * π / 3) = (((r + 1 : ℕ) : ℝ) * π / 3) + (q : ℝ) * π := by
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_pi]
      have h3 : ((-1 : ℝ) ^ 3) ^ q = (-1 : ℝ) ^ q := by norm_num
      rw [h3]
      have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
      calc
        (-1 : ℝ) ^ q * (-1 : ℝ) ^ r * ((-1 : ℝ) ^ q * Real.cos (((r + 1 : ℕ) : ℝ) * π / 3))
          = ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * ((-1 : ℝ) ^ r * Real.cos (((r + 1 : ℕ) : ℝ) * π / 3)) := by ring
        _ = (-1 : ℝ) ^ r * Real.cos (((r + 1 : ℕ) : ℝ) * π / 3) := by rw [hsq, one_mul]
    rw [hcos_mod m]
    have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    interval_cases hr : m % 3
    · have hm : (m + 1) % 3 = 1 := by omega
      simp [hm, Real.cos_pi_div_three]
    · have hm : (m + 1) % 3 = 2 := by omega
      have h23 : (2 : ℝ) * π / 3 = π - π / 3 := by ring
      simp only [hm, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, pow_one, Nat.cast_add, Nat.cast_one]
      rw [show ((1 : ℝ) + 1) * π / 3 = 2 * π / 3 by ring, h23, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
    · have hm : (m + 1) % 3 = 0 := by omega
      simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [show ((2 : ℝ) + 1) * π / 3 = π by ring, Real.cos_pi]; norm_num
  have hblock_nn : ∀ q : ℕ, 0 ≤ a (3 * q) + a (3 * q + 1) + a (3 * q + 2) := by
    intro q
    have h0 : (3 * q + 1) % 3 ≠ 0 := by omega
    have h1 : (3 * q + 1 + 1) % 3 ≠ 0 := by omega
    have h2 : (3 * q + 2 + 1) % 3 = 0 := by omega
    dsimp only [a]
    rw [hsign (3 * q), hsign (3 * q + 1), hsign (3 * q + 2),
      ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    have d0 : (0 : ℝ) < ((3 * q + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have d1 : (0 : ℝ) < ((3 * q + 1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle0 : ((3 * q + 1 : ℕ) : ℝ) ^ 2 ≤ ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (by omega : 3 * q + 1 ≤ 3 * q + 2 + 1)
    have hle1 : ((3 * q + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (by omega : 3 * q + 1 + 1 ≤ 3 * q + 2 + 1)
    have hinv0 : (1 / 2 : ℝ) / ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) / ((3 * q + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) d0 hle0
    have hinv1 : (1 / 2 : ℝ) / ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) / ((3 * q + 1 + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) d1 hle1
    have hcancel : (1 / 2 : ℝ) / ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 +
        (1 / 2 : ℝ) / ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 +
        (-1 : ℝ) / ((3 * q + 2 + 1 : ℕ) : ℝ) ^ 2 = 0 := by ring
    linarith only [hinv0, hinv1, hcancel]
  have hfirst : (1 / 2 : ℝ) ≤ a 0 + a 1 + a 2 := by
    dsimp only [a]
    rw [hsign 0, hsign 1, hsign 2]
    norm_num
  have hpart : ∀ K : ℕ, 1 ≤ K → (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range (3 * K), a m := by
    intro K hK
    induction K with
    | zero => omega
    | succ J ih =>
      have hsplit : ∑ m ∈ Finset.range (3 * (J + 1)), a m =
          (∑ m ∈ Finset.range (3 * J), a m) + (a (3 * J) + a (3 * J + 1) + a (3 * J + 2)) := by
        rw [show 3 * (J + 1) = 3 * J + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [hsplit]
      cases J with
      | zero => simpa using hfirst
      | succ J' =>
        linarith only [ih (by omega), hblock_nn (J' + 1)]
  refine ⟨hsumm, ?_⟩
  have htend : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range (3 * K), a m) atTop (𝓝 (∑' m, a m)) :=
    hsumm.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
  exact ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with K hK; exact hpart K hK)

/-- Power series of `log ‖1 + w‖` for `‖w‖ < 1`, specialized to `w = a * exp(i φ)`. -/
private theorem hasSum_log_norm_one_add_polar {a φ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m * a ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) / ((m + 1 : ℕ) : ℝ))
      (Real.log ‖(1 : ℂ) + (a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖) := by
  let z : ℂ := (a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ha1
  have hC := Complex.hasSum_taylorSeries_log hz
  have hre : HasSum (fun n : ℕ => ((-1 : ℂ) ^ (n + 1) * z ^ n / (n : ℂ)).re) (Complex.log (1 + z)).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hC).congr (fun s => by simp)
  rw [Complex.log_re] at hre
  rw [← hasSum_nat_add_iff' (k := 1)] at hre
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.cast_zero, div_zero, Complex.zero_re,
    sub_zero] at hre
  refine hre.congr_fun fun m => ?_
  have hzpow : z ^ (m + 1) =
      ((a ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  have hsign : (-1 : ℂ) ^ (m + 1 + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
    rw [show m + 1 + 1 = m + 2 by omega, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
    push_cast; rfl
  have hexp_re : (Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I)).re =
      Real.cos (((m + 1 : ℕ) : ℝ) * φ) :=
    Complex.exp_ofReal_mul_I_re _
  rw [hsign, hzpow, ← Complex.ofReal_natCast]
  have hpull : (((-1 : ℝ) ^ m : ℝ) : ℂ) *
      (((a ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I)) /
      (((m + 1 : ℕ) : ℝ) : ℂ) =
      ((((-1 : ℝ) ^ m * a ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ)) : ℂ) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I) := by
    push_cast; ring
  rw [hpull, Complex.re_ofReal_mul, hexp_re]
  ring

private def radialF1 (N : ℕ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 3),
    Real.log ‖(1 : ℂ) + ((r * (2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖

private def radialF2 (N : ℕ) (r : ℝ) : ℝ :=
  ∫ θ in (π / 3)..(π / 2),
    Real.log ‖(1 : ℂ) + ((r * (2 * Real.cos θ) : ℝ) : ℂ) * Complex.exp ((-((N : ℝ) * θ) : ℝ) * Complex.I)‖

/-- Uniformly convergent series identity for `radialF1 N r + radialF2 N r` when `0 ≤ r < 1`. -/
private theorem radial_series_eq {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialF1 N r + radialF2 N r =
      ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) *
        ((∫ θ in (0 : ℝ)..(π / 3), (2 * Real.cos θ)⁻¹ ^ (m + 1) * Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ)) +
         (∫ θ in (π / 3)..(π / 2), (2 * Real.cos θ) ^ (m + 1) * Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ))) := by
  have hswap : ∀ {a b : ℝ} (hab : a ≤ b) (g : ℕ → ℝ → ℝ) (F : ℝ → ℝ),
      (∀ m, ContinuousOn (g m) (Set.Icc a b)) →
      (∀ m, ∀ θ ∈ Set.Icc a b, |g m θ| ≤ r ^ (m + 1)) →
      (∀ θ ∈ Set.Icc a b, HasSum (fun m => g m θ) (F θ)) →
      (∫ θ in a..b, F θ) = ∑' m : ℕ, ∫ θ in a..b, g m θ := by
    intro a b hab g F hcont hbd hhs
    have hgeom : Summable (fun m : ℕ => r ^ (m + 1)) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_right r |>.congr (fun m => by rw [pow_succ])
    have hg_int : ∀ m, Integrable (g m) (volume.restrict (Set.Ioc a b)) := fun m =>
      (hcont m).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsum_norm : Summable (fun m => ∫ θ in Set.Ioc a b, ‖g m θ‖) := by
      refine Summable.of_nonneg_of_le
        (fun m => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
        (fun m => ?_) (hgeom.mul_left (b - a))
      calc
        ∫ θ in Set.Ioc a b, ‖g m θ‖ ≤ ∫ _ in Set.Ioc a b, r ^ (m + 1) :=
          setIntegral_mono_on (hg_int m).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc (fun θ hθ => by simpa [Real.norm_eq_abs] using hbd m θ (Set.Ioc_subset_Icc_self hθ))
        _ = (b - a) * r ^ (m + 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith only [hab])]
    have hts := integral_tsum_of_summable_integral_norm hg_int hsum_norm
    rw [intervalIntegral.integral_of_le hab]
    have hcongr : ∫ θ in Set.Ioc a b, F θ = ∫ θ in Set.Ioc a b, ∑' m, g m θ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      exact (hhs θ (Set.Ioc_subset_Icc_self hθ)).tsum_eq.symm
    rw [hcongr, ← hts]
    apply tsum_congr; intro m
    rw [intervalIntegral.integral_of_le hab]
  let g1 (m : ℕ) (θ : ℝ) : ℝ :=
    ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) *
      ((2 * Real.cos θ)⁻¹ ^ (m + 1) * Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ))
  let g2 (m : ℕ) (θ : ℝ) : ℝ :=
    ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) *
      ((2 * Real.cos θ) ^ (m + 1) * Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ))
  have hbd1 : ∀ m, ∀ θ ∈ Set.Icc (0 : ℝ) (π / 3), |g1 m θ| ≤ r ^ (m + 1) := by
    intro m θ hθ
    have h2c_ge : 1 ≤ 2 * Real.cos θ := by
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos]) hθ.2
      rw [Real.cos_pi_div_three] at hle; linarith only [hle]
    have hinv_nn : 0 ≤ (2 * Real.cos θ)⁻¹ := by positivity
    dsimp only [g1]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
      abs_of_nonneg (pow_nonneg hr0 _), abs_of_nonneg (pow_nonneg hinv_nn _)]
    have hdiv1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Nat.succ_pos m)) (by positivity)
    have hpow1 : (2 * Real.cos θ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ hinv_nn (inv_le_one_of_one_le₀ h2c_ge)
    have hcos1 : |Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hp1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) ≤ r ^ (m + 1) := by
      calc _ ≤ 1 * r ^ (m + 1) := mul_le_mul_of_nonneg_right hdiv1 (pow_nonneg hr0 _)
        _ = r ^ (m + 1) := one_mul _
    have hp2 : (2 * Real.cos θ)⁻¹ ^ (m + 1) * |Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ)| ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hpow1 hcos1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      _ ≤ r ^ (m + 1) * 1 := mul_le_mul hp1 hp2 (by positivity) (pow_nonneg hr0 _)
      _ = r ^ (m + 1) := mul_one _
  have hbd2 : ∀ m, ∀ θ ∈ Set.Icc (π / 3) (π / 2), |g2 m θ| ≤ r ^ (m + 1) := by
    intro m θ hθ
    have h2c_le : 2 * Real.cos θ ≤ 1 := by
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos, hθ.2]) hθ.1
      rw [Real.cos_pi_div_three] at hle; linarith only [hle]
    have h2c_nn : 0 ≤ 2 * Real.cos θ :=
      mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩)
    dsimp only [g2]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
      abs_of_nonneg (pow_nonneg hr0 _), abs_of_nonneg (pow_nonneg h2c_nn _)]
    have hdiv1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Nat.succ_pos m)) (by positivity)
    have hpow1 : (2 * Real.cos θ) ^ (m + 1) ≤ 1 := pow_le_one₀ h2c_nn h2c_le
    have hcos1 : |Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hp1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) ≤ r ^ (m + 1) := by
      calc _ ≤ 1 * r ^ (m + 1) := mul_le_mul_of_nonneg_right hdiv1 (pow_nonneg hr0 _)
        _ = r ^ (m + 1) := one_mul _
    have hp2 : (2 * Real.cos θ) ^ (m + 1) * |Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ)| ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hpow1 hcos1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      _ ≤ r ^ (m + 1) * 1 := mul_le_mul hp1 hp2 (by positivity) (pow_nonneg hr0 _)
      _ = r ^ (m + 1) := mul_one _
  have hc1 : ∀ m, ContinuousOn (g1 m) (Set.Icc 0 (π / 3)) := fun m => by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
    intro θ hθ
    have hc : Real.cos θ ≠ 0 :=
      (cos_pos_on_Icc_pi_div_3 (by rwa [Set.uIcc_of_le (by positivity)])).ne'
    exact (((continuousAt_const.mul Real.continuous_cos.continuousAt).inv₀
      (mul_ne_zero two_ne_zero hc)).pow (m + 1)).continuousWithinAt
  have hc2 : ∀ m, Continuous (g2 m) := fun m =>
    continuous_const.mul (((continuous_const.mul Real.continuous_cos).pow (m + 1)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have h1 : radialF1 N r = ∑' m : ℕ, ∫ θ in (0 : ℝ)..(π / 3), g1 m θ := by
    apply hswap (by positivity : (0 : ℝ) ≤ π / 3) g1 _ hc1 hbd1
    intro θ hθ
    have h2c_ge : 1 ≤ 2 * Real.cos θ := by
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos]) hθ.2
      rw [Real.cos_pi_div_three] at hle; linarith only [hle]
    have ha0 : 0 ≤ r * (2 * Real.cos θ)⁻¹ := by positivity
    have ha1 : r * (2 * Real.cos θ)⁻¹ < 1 := by
      calc r * (2 * Real.cos θ)⁻¹ ≤ r * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h2c_ge) hr0
        _ = r := mul_one _
        _ < 1 := hr1
    refine (hasSum_log_norm_one_add_polar ha0 ha1).congr_fun fun m => ?_
    dsimp only [g1]
    rw [mul_pow, Nat.cast_mul, ← mul_assoc (((m + 1 : ℕ) : ℝ)) (N : ℝ) θ]
    simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have h2 : radialF2 N r = ∑' m : ℕ, ∫ θ in (π / 3)..(π / 2), g2 m θ := by
    apply hswap (by linarith [pi_pos] : π / 3 ≤ π / 2) g2 _ (fun m => (hc2 m).continuousOn) hbd2
    intro θ hθ
    have h2c_le : 2 * Real.cos θ ≤ 1 := by
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos, hθ.2]) hθ.1
      rw [Real.cos_pi_div_three] at hle; linarith only [hle]
    have h2c_nn : 0 ≤ 2 * Real.cos θ :=
      mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩)
    have ha0 : 0 ≤ r * (2 * Real.cos θ) := mul_nonneg hr0 h2c_nn
    have ha1 : r * (2 * Real.cos θ) < 1 := by
      calc r * (2 * Real.cos θ) ≤ r * 1 := mul_le_mul_of_nonneg_left h2c_le hr0
        _ = r := mul_one _
        _ < 1 := hr1
    refine (hasSum_log_norm_one_add_polar ha0 ha1).congr_fun fun m => ?_
    dsimp only [g2]
    rw [mul_pow, show ((m + 1 : ℕ) : ℝ) * -((N : ℝ) * θ) = -((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ) by push_cast; ring,
      Real.cos_neg]
    ring
  rw [h1, h2]
  have hs1 : Summable (fun m : ℕ => ∫ θ in (0 : ℝ)..(π / 3), g1 m θ) := by
    have hgeom : Summable (fun m : ℕ => (π / 3) * r ^ (m + 1)) :=
      ((summable_geometric_of_lt_one hr0 hr1).mul_right r |>.congr (fun m => by rw [pow_succ])).mul_left _
    refine Summable.of_norm_bounded hgeom (fun m => ?_)
    rw [Real.norm_eq_abs]
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity : (0 : ℝ) ≤ π / 3)).trans ?_
    calc
      ∫ θ in (0 : ℝ)..(π / 3), |g1 m θ| ≤ ∫ _ in (0 : ℝ)..(π / 3), r ^ (m + 1) :=
        intervalIntegral.integral_mono_on (by positivity)
          ((by rw [Set.uIcc_of_le (by positivity)]; exact (hc1 m).abs :
            ContinuousOn (fun θ => |g1 m θ|) (Set.uIcc 0 (π / 3))).intervalIntegrable)
          intervalIntegrable_const (hbd1 m)
      _ = (π / 3) * r ^ (m + 1) := by simp
  have hs2 : Summable (fun m : ℕ => ∫ θ in (π / 3)..(π / 2), g2 m θ) := by
    have hgeom : Summable (fun m : ℕ => (π / 6) * r ^ (m + 1)) :=
      ((summable_geometric_of_lt_one hr0 hr1).mul_right r |>.congr (fun m => by rw [pow_succ])).mul_left _
    refine Summable.of_norm_bounded hgeom (fun m => ?_)
    rw [Real.norm_eq_abs]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [pi_pos] : π / 3 ≤ π / 2)).trans ?_
    calc
      ∫ θ in (π / 3)..(π / 2), |g2 m θ| ≤ ∫ _ in (π / 3)..(π / 2), r ^ (m + 1) :=
        intervalIntegral.integral_mono_on (by linarith [pi_pos])
          ((hc2 m).abs.intervalIntegrable (π / 3) (π / 2)) intervalIntegrable_const (hbd2 m)
      _ = (π / 6) * r ^ (m + 1) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hs1.tsum_add hs2]
  apply tsum_congr; intro m
  dsimp only [g1, g2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem cos_mul_pi_div_three_of_mod_six {N : ℕ} (hN6 : N % 6 = 5) :
    Real.cos ((N : ℝ) * (π / 3)) = 1 / 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, N = 6 * q + 5 := ⟨N / 6, by omega⟩
  rw [hq]; push_cast
  rw [show (6 * (q : ℝ) + 5) * (π / 3) = -(π / 3) + ((q + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_three]

private theorem conj_circleMap (θ : ℝ) :
    circleMap 0 1 (2 * π - θ) = conj (circleMap 0 1 θ) := by
  rw [circleMap, circleMap, zero_add, zero_add, Complex.ofReal_one, one_mul, one_mul,
    ← Complex.exp_conj]
  have h1 : Complex.exp (((2 * π - θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * π * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, Complex.exp_two_pi_mul_I, one_mul]; congr 1; simp

/-- Explicit real integral formula `log rho = (2 / π) * ∫_0^{π/3} log (2 cos θ) dθ`. -/
theorem log_rho_eq_integral :
    Real.log rho = (2 / π) * ∫ θ in (0 : ℝ)..(π / 3), Real.log (2 * Real.cos θ) := by
  rw [rho_jensen, Real.log_exp, circleAverage_def, smul_eq_mul]
  have hsym : ∀ θ : ℝ, posLog ‖1 + circleMap 0 1 (2 * π - θ)‖ = posLog ‖1 + circleMap 0 1 θ‖ := fun θ => by
    have hnorm : ‖1 + circleMap 0 1 (2 * π - θ)‖ = ‖1 + circleMap 0 1 θ‖ := by
      have h1 : 1 + circleMap 0 1 (2 * π - θ) = conj (1 + circleMap 0 1 θ) := by
        rw [conj_circleMap θ, map_add, map_one]
      rw [h1, Complex.norm_conj]
    rw [hnorm]
  have hcont_pl : Continuous (fun θ : ℝ => posLog ‖1 + circleMap 0 1 θ‖) :=
    continuous_posLog.comp ((continuous_const.add (continuous_circleMap 0 1)).norm)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (b := π) (a := (0 : ℝ)) (c := 2 * π)
    (hcont_pl.intervalIntegrable (μ := volume) 0 π) (hcont_pl.intervalIntegrable (μ := volume) π (2 * π))
  have h2nd : (∫ θ in π..(2 * π), posLog ‖1 + circleMap 0 1 θ‖) =
      ∫ θ in (0 : ℝ)..π, posLog ‖1 + circleMap 0 1 θ‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun θ => posLog ‖1 + circleMap 0 1 θ‖) (a := (0 : ℝ)) (b := π) (d := 2 * π)
    simp only [sub_zero, show 2 * π - π = π by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr (fun θ _ => hsym θ)
  rw [← hsplit, h2nd]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun θ => posLog ‖1 + circleMap 0 1 θ‖) (a := (0 : ℝ)) (b := π / 2) (c := 2) (by norm_num)
  simp only [mul_zero, show 2 * (π / 2) = π by ring, smul_eq_mul] at hsub
  have heq_two : (2 * π)⁻¹ *
      ((∫ θ in (0 : ℝ)..π, posLog ‖1 + circleMap 0 1 θ‖) +
       (∫ θ in (0 : ℝ)..π, posLog ‖1 + circleMap 0 1 θ‖)) =
      (2 / π) * ∫ u in (0 : ℝ)..(π / 2), posLog ‖1 + circleMap 0 1 (2 * u)‖ := by
    rw [hsub]; field_simp [pi_ne_zero]; ring
  rw [heq_two]
  apply congrArg ((2 / π) * ·)
  have hnorm_1 : ∀ u : ℝ, 0 ≤ u → u ≤ π / 2 → ‖1 + circleMap 0 1 (2 * u)‖ = 2 * Real.cos u := by
    intro u hu0 hu2
    have hcm : circleMap 0 1 (2 * u) = Complex.exp (2 * (u : ℂ) * Complex.I) := by
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul]; congr 1; push_cast; ring
    rw [hcm]
    have hfac : (1 : ℂ) + Complex.exp (2 * (u : ℂ) * Complex.I) =
        Complex.exp ((u : ℂ) * Complex.I) * (2 * Real.cos u : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have : 2 * ((Complex.exp ((u : ℂ) * Complex.I) + Complex.exp (-(u : ℂ) * Complex.I)) / 2) =
          Complex.exp ((u : ℂ) * Complex.I) + Complex.exp (-(u : ℂ) * Complex.I) := by ring
      rw [this, mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have ha : (u : ℂ) * Complex.I + (u : ℂ) * Complex.I = 2 * (u : ℂ) * Complex.I := by ring
      have hb : (u : ℂ) * Complex.I + -(u : ℂ) * Complex.I = 0 := by ring
      rw [ha, hb, Complex.exp_zero]; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcn : 0 ≤ 2 * Real.cos u :=
      mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hu2⟩)
    rw [show (2 : ℂ) * (Real.cos u : ℂ) = ((2 * Real.cos u : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcn]
  have hcont_u : Continuous (fun u : ℝ => posLog ‖1 + circleMap 0 1 (2 * u)‖) :=
    hcont_pl.comp (continuous_const.mul continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 3)
    (hcont_u.intervalIntegrable (μ := volume) 0 (π / 3))
    (hcont_u.intervalIntegrable (μ := volume) (π / 3) (π / 2))]
  have hzero : ∫ u in (π / 3)..(π / 2), posLog ‖1 + circleMap 0 1 (2 * u)‖ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      dsimp only
      rw [Set.uIcc_of_le (by linarith [pi_pos])] at hu
      rw [hnorm_1 u (by linarith [pi_pos, hu.1]) hu.2]
      have hle : 2 * Real.cos u ≤ 1 := by
        have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos, hu.2]) hu.1
        rw [Real.cos_pi_div_three] at this; linarith only [this]
      have hnn : 0 ≤ 2 * Real.cos u := mul_nonneg zero_le_two
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hu.1], hu.2⟩)
      rw [posLog, max_eq_left (Real.log_nonpos hnn hle)]
  rw [hzero, add_zero]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [Set.uIcc_of_le (by positivity)] at hu
  rw [hnorm_1 u hu.1 (by linarith [pi_pos, hu.2])]
  have hge : 1 ≤ 2 * Real.cos u := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [pi_pos]) hu.2
    rw [Real.cos_pi_div_three] at this; linarith only [this]
  rw [posLog, max_eq_right (Real.log_nonneg hge)]

/-- Integral representation of `log M(trinom (6*k)) - log rho`. -/
private theorem trinom_diff_eq {k : ℕ} (hk : 1 ≤ k) :
    Real.log (M (trinom (6 * k))) - Real.log rho =
      (2 / π) * (radialF1 (2 * (6 * k) - 1) 1 + radialF2 (2 * (6 * k) - 1) 1) := by
  set n : ℕ := 6 * k
  set N : ℕ := 2 * n - 1
  have hN6 : N % 6 = 5 := by omega
  have hcosN3 : Real.cos ((N : ℝ) * (π / 3)) = 1 / 2 := cos_mul_pi_div_three_of_mod_six hN6
  have hlogM : Real.log (M (trinom n)) =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2),
        Real.log ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖ := by
    rw [log_M_eq_integral]
    simp_rw [eval1_toLaurent]
    have htr : ∀ z : ℂ, ((trinom n).map (Int.castRingHom ℂ)).eval z = z ^ n + z + 1 := fun z => by
      rw [trinom, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
    simp_rw [htr]
    rw [← circleAverage_eq_unitCircle (fun z : ℂ => Real.log ‖z ^ n + z + 1‖),
      circleAverage_def, smul_eq_mul]
    have hsym : ∀ θ : ℝ, Real.log ‖circleMap 0 1 (2 * π - θ) ^ n + circleMap 0 1 (2 * π - θ) + 1‖ =
        Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖ := fun θ => by
      have hnorm : ‖circleMap 0 1 (2 * π - θ) ^ n + circleMap 0 1 (2 * π - θ) + 1‖ =
          ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖ := by
        have h1 : circleMap 0 1 (2 * π - θ) ^ n + circleMap 0 1 (2 * π - θ) + 1 =
            conj (circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1) := by
          rw [conj_circleMap θ, map_add, map_add, map_pow, map_one]
        rw [h1, Complex.norm_conj]
      rw [hnorm]
    have hint_full : IntervalIntegrable
        (fun θ => Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖) volume 0 (2 * π) := by
      have h0 := Polynomial.intervalIntegrable_mahlerMeasure ((trinom n).map (Int.castRingHom ℂ))
      have heq : (fun θ => Real.log ‖((trinom n).map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) =
          fun θ => Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖ := by
        funext θ; rw [htr]
      rwa [heq] at h0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (b := π) (a := (0 : ℝ)) (c := 2 * π)
      (hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [pi_pos]⟩))))
      (hint_full.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [pi_pos]⟩)) Set.right_mem_uIcc))
    have h2nd : (∫ θ in π..(2 * π), Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖) =
        ∫ θ in (0 : ℝ)..π, Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖ := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun θ => Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖) (a := (0 : ℝ)) (b := π) (d := 2 * π)
      simp only [sub_zero, show 2 * π - π = π by ring] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr (fun θ _ => hsym θ)
    rw [← hsplit, h2nd]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun θ => Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖)
      (a := (0 : ℝ)) (b := π / 2) (c := 2) (by norm_num)
    simp only [mul_zero, show 2 * (π / 2) = π by ring, smul_eq_mul] at hsub
    have heq_two : (2 * π)⁻¹ *
        ((∫ θ in (0 : ℝ)..π, Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖) +
         (∫ θ in (0 : ℝ)..π, Real.log ‖circleMap 0 1 θ ^ n + circleMap 0 1 θ + 1‖)) =
        (2 / π) * ∫ u in (0 : ℝ)..(π / 2), Real.log ‖circleMap 0 1 (2 * u) ^ n + circleMap 0 1 (2 * u) + 1‖ := by
      rw [hsub]; field_simp [pi_ne_zero]; ring
    rw [heq_two]
    apply congrArg ((2 / π) * ·)
    apply intervalIntegral.integral_congr
    intro θ _
    apply congrArg Real.log
    have hcm : circleMap 0 1 (2 * θ) = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul]; congr 1; push_cast; ring
    rw [hcm, ← Complex.exp_natCast_mul]
    have hfac : Complex.exp ((n : ℂ) * (2 * (θ : ℂ) * Complex.I)) +
        Complex.exp (2 * (θ : ℂ) * Complex.I) + 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          ((2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have hNcast : ((N : ℝ) : ℂ) = 2 * (n : ℂ) - 1 := by
        dsimp only [N]
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
      have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I) =
          Complex.exp ((n : ℂ) * (2 * (θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1
        rw [Complex.ofReal_mul, hNcast]; ring
      have h2 : Complex.exp ((θ : ℂ) * Complex.I) * (2 * ((Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp (-(θ : ℂ) * Complex.I)) / 2)) =
          Complex.exp (2 * (θ : ℂ) * Complex.I) + 1 := by
        have : 2 * ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2) =
            Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by ring
        rw [this, mul_add, ← Complex.exp_add, ← Complex.exp_add]
        have ha : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by ring
        have hb : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [ha, hb, Complex.exp_zero]
      rw [mul_add, h1]; linear_combination -h2
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hlogM, log_rho_eq_integral, ← mul_sub]
  congr 1
  have hnz_all : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
      ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖ ≠ 0 := by
    intro θ hθ hz
    have hzero : (2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I) = 0 :=
      norm_eq_zero.mp hz
    have hnorm : 2 * Real.cos θ = 1 := by
      have h1 : (2 * Real.cos θ : ℂ) = -Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I) := by
        linear_combination hzero
      have h2 := congrArg norm h1
      rw [norm_neg, Complex.norm_exp_ofReal_mul_I] at h2
      have hcn : 0 ≤ 2 * Real.cos θ := mul_nonneg zero_le_two
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩)
      rw [show (2 : ℂ) * (Real.cos θ : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcn] at h2
      exact h2
    have hθ3 : θ = π / 3 := by
      have hcos : Real.cos θ = Real.cos (π / 3) := by rw [Real.cos_pi_div_three]; linarith
      exact Real.injOn_cos ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩ ⟨by positivity, by linarith [pi_pos]⟩ hcos
    rw [hθ3, Real.cos_pi_div_three] at hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
    have hre' : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
    rw [hre', zero_mul, sub_zero] at hre
    linarith only [hre, hcosN3]
  have hcont_all : ContinuousOn (fun θ : ℝ =>
      Real.log ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖)
      (Set.Icc 0 (π / 2)) := by
    intro θ hθ
    have hc1 : ContinuousAt (fun t : ℝ =>
        ‖(2 * Real.cos t : ℂ) + Complex.exp (((N : ℝ) * t : ℝ) * Complex.I)‖) θ :=
      (((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)).add
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))).norm).continuousAt
    exact (hc1.log (hnz_all θ hθ)).continuousWithinAt
  have hint_a : IntervalIntegrable (fun θ : ℝ =>
      Real.log ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖) volume 0 (π / 3) :=
    (hcont_all.mono (by rw [Set.uIcc_of_le (by positivity)]; exact Set.Icc_subset_Icc_right (by linarith [pi_pos]))).intervalIntegrable
  have hint_b : IntervalIntegrable (fun θ : ℝ =>
      Real.log ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖) volume (π / 3) (π / 2) :=
    (hcont_all.mono (by rw [Set.uIcc_of_le (by linarith [pi_pos])]; exact Set.Icc_subset_Icc_left (by positivity))).intervalIntegrable
  have hsplit_all := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
  rw [← hsplit_all]
  have hcont_log2c : ContinuousOn (fun θ : ℝ => Real.log (2 * Real.cos θ)) (Set.uIcc 0 (π / 3)) := by
    intro θ hθ
    have hpos : 0 < 2 * Real.cos θ := mul_pos two_pos (cos_pos_on_Icc_pi_div_3 hθ)
    exact ((continuousAt_const.mul Real.continuous_cos.continuousAt).log hpos.ne').continuousWithinAt
  have hpart1 : (∫ θ in (0 : ℝ)..(π / 3),
      Real.log ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖) -
      (∫ θ in (0 : ℝ)..(π / 3), Real.log (2 * Real.cos θ)) = radialF1 N 1 := by
    rw [← intervalIntegral.integral_sub hint_a hcont_log2c.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    have h2c_pos : 0 < 2 * Real.cos θ := mul_pos two_pos (cos_pos_on_Icc_pi_div_3 hθ)
    have hθ' : θ ∈ Set.Icc 0 (π / 2) := by
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩
    rw [← Real.log_div (hnz_all θ hθ') h2c_pos.ne']
    apply congrArg Real.log
    have hdiv : ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖ / (2 * Real.cos θ) =
        ‖(((1 * (2 * Real.cos θ)⁻¹ : ℝ) : ℂ)) * ((2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul, abs_of_pos (inv_pos.mpr h2c_pos)]
      ring
    rw [hdiv]
    apply congrArg norm
    have h2c_ne : (2 * (Real.cos θ : ℂ)) ≠ 0 := by exact_mod_cast h2c_pos.ne'
    rw [one_mul, mul_add, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      inv_mul_cancel₀ h2c_ne]
  have hpart2 : (∫ θ in (π / 3)..(π / 2),
      Real.log ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖) = radialF2 N 1 := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    apply congrArg Real.log
    have hmul : ‖(2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)‖ =
        ‖Complex.exp ((-((N : ℝ) * θ) : ℝ) * Complex.I) *
          ((2 * Real.cos θ : ℂ) + Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I))‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hmul]
    apply congrArg norm
    rw [mul_add, ← Complex.exp_add]
    have h0 : ((-((N : ℝ) * θ) : ℝ) : ℂ) * Complex.I + (((N : ℝ) * θ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
    push_cast; ring
  linarith only [hpart1, hpart2]

/-- Radial continuity at `r = 1⁻` for `radialF1 N r + radialF2 N r` when `N % 6 = 5`. -/
private theorem radial_tendsto_one {N : ℕ} (hN6 : N % 6 = 5) :
    Tendsto (fun r : ℝ => radialF1 N r + radialF2 N r) (𝓝[<] (1 : ℝ))
      (𝓝 (radialF1 N 1 + radialF2 N 1)) := by
  have hcosN3 : Real.cos ((N : ℝ) * (π / 3)) = 1 / 2 := cos_mul_pi_div_three_of_mod_six hN6
  let g1 (p : ℝ × ℝ) : ℝ :=
    Real.log ‖(1 : ℂ) + ((p.1 * (2 * Real.cos p.2)⁻¹ : ℝ) : ℂ) * Complex.exp (((N : ℝ) * p.2 : ℝ) * Complex.I)‖
  let g2 (p : ℝ × ℝ) : ℝ :=
    Real.log ‖(1 : ℂ) + ((p.1 * (2 * Real.cos p.2) : ℝ) : ℂ) * Complex.exp ((-((N : ℝ) * p.2) : ℝ) * Complex.I)‖
  have hnz1 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (π / 3),
      ‖(1 : ℂ) + ((p.1 * (2 * Real.cos p.2)⁻¹ : ℝ) : ℂ) * Complex.exp (((N : ℝ) * p.2 : ℝ) * Complex.I)‖ ≠ 0 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩ hz
    have hzero : (1 : ℂ) + ((r * (2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I) = 0 :=
      norm_eq_zero.mp hz
    have h2c_ge : 1 ≤ 2 * Real.cos θ := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos]) hθ.2
      rw [Real.cos_pi_div_three] at this; linarith only [this]
    have hinv_le : (2 * Real.cos θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2c_ge
    have hinv_pos : 0 < (2 * Real.cos θ)⁻¹ := by positivity
    have h1 : (1 : ℂ) = -(((r * (2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I)) := by
      linear_combination hzero
    have h2 := congrArg norm h1
    rw [norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.1 hinv_pos.le), Complex.norm_exp_ofReal_mul_I, mul_one] at h2
    have hr1 : r = 1 := by nlinarith only [hr.1, hr.2, hinv_pos, hinv_le, h2]
    have h2c1 : 2 * Real.cos θ = 1 := by
      have hinv1 : (2 * Real.cos θ)⁻¹ = 1 := by rw [hr1, one_mul] at h2; exact h2.symm
      have := congrArg Inv.inv hinv1; simpa using this
    have hθ3 : θ = π / 3 := by
      have hcos : Real.cos θ = Real.cos (π / 3) := by rw [Real.cos_pi_div_three]; linarith
      exact Real.injOn_cos ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩ ⟨by positivity, by linarith [pi_pos]⟩ hcos
    rw [hr1, h2c1, hθ3, inv_one, mul_one] at hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_one, one_mul,
      Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
    linarith only [hre, hcosN3]
  have hnz2 : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (π / 3) (π / 2),
      ‖(1 : ℂ) + ((p.1 * (2 * Real.cos p.2) : ℝ) : ℂ) * Complex.exp ((-((N : ℝ) * p.2) : ℝ) * Complex.I)‖ ≠ 0 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩ hz
    have hzero : (1 : ℂ) + ((r * (2 * Real.cos θ) : ℝ) : ℂ) * Complex.exp ((-((N : ℝ) * θ) : ℝ) * Complex.I) = 0 :=
      norm_eq_zero.mp hz
    have h2c_le : 2 * Real.cos θ ≤ 1 := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos, hθ.2]) hθ.1
      rw [Real.cos_pi_div_three] at this; linarith only [this]
    have h2c_nn : 0 ≤ 2 * Real.cos θ :=
      mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩)
    have h1 : (1 : ℂ) = -(((r * (2 * Real.cos θ) : ℝ) : ℂ) * Complex.exp ((-((N : ℝ) * θ) : ℝ) * Complex.I)) := by
      linear_combination hzero
    have h2 := congrArg norm h1
    rw [norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.1 h2c_nn), Complex.norm_exp_ofReal_mul_I, mul_one] at h2
    have hr1 : r = 1 := by nlinarith only [hr.1, hr.2, h2c_nn, h2c_le, h2]
    have h2c1 : 2 * Real.cos θ = 1 := by rw [hr1, one_mul] at h2; exact h2.symm
    have hθ3 : θ = π / 3 := by
      have hcos : Real.cos θ = Real.cos (π / 3) := by rw [Real.cos_pi_div_three]; linarith
      exact Real.injOn_cos ⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos, hθ.2]⟩
        ⟨by positivity, by linarith [pi_pos]⟩ hcos
    rw [hr1, h2c1, hθ3, mul_one] at hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_one, one_mul,
      Complex.exp_ofReal_mul_I_re, Complex.zero_re, Real.cos_neg] at hre
    linarith only [hre, hcosN3]
  have hg1_cont : ContinuousOn g1 (Set.Icc 0 1 ×ˢ Set.Icc 0 (π / 3)) := by
    intro p hp
    have hcos_pos : 0 < Real.cos p.2 :=
      cos_pos_on_Icc_pi_div_3 (by rw [Set.uIcc_of_le (by positivity)]; exact hp.2)
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1 * (2 * Real.cos q.2)⁻¹) p :=
      continuous_fst.continuousAt.mul
        ((continuousAt_const.mul (Real.continuous_cos.comp continuous_snd).continuousAt).inv₀
          (mul_ne_zero two_ne_zero hcos_pos.ne'))
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => Complex.exp (((N : ℝ) * q.2 : ℝ) * Complex.I)) p :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul continuous_const)).continuousAt
    have hinner : ContinuousAt (fun q : ℝ × ℝ =>
        ‖(1 : ℂ) + ((q.1 * (2 * Real.cos q.2)⁻¹ : ℝ) : ℂ) * Complex.exp (((N : ℝ) * q.2 : ℝ) * Complex.I)‖) p :=
      (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp hc1).mul hc2)).norm
    exact (hinner.log (hnz1 p hp)).continuousWithinAt
  have hg2_cont : ContinuousOn g2 (Set.Icc 0 1 ×ˢ Set.Icc (π / 3) (π / 2)) := by
    intro p hp
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1 * (2 * Real.cos q.2)) p :=
      continuous_fst.continuousAt.mul (continuousAt_const.mul (Real.continuous_cos.comp continuous_snd).continuousAt)
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => Complex.exp ((-((N : ℝ) * q.2) : ℝ) * Complex.I)) p :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_snd).neg)).mul continuous_const)).continuousAt
    have hinner : ContinuousAt (fun q : ℝ × ℝ =>
        ‖(1 : ℂ) + ((q.1 * (2 * Real.cos q.2) : ℝ) : ℂ) * Complex.exp ((-((N : ℝ) * q.2) : ℝ) * Complex.I)‖) p :=
      (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp hc1).mul hc2)).norm
    exact (hinner.log (hnz2 p hp)).continuousWithinAt
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg1_cont
  obtain ⟨M2, hM2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg2_cont
  have hle_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] (1 : ℝ) :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr => ⟨hr.1.le, hr.2.le⟩)
  have hlim1 : Tendsto (radialF1 N) (𝓝[<] (1 : ℝ)) (𝓝 (radialF1 N 1)) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have hEq1 : radialF1 N = fun r => ∫ θ in Set.Ioc (0 : ℝ) (π / 3), g1 (r, θ) := by
      funext r; exact intervalIntegral.integral_of_le (by positivity)
    rw [hEq1]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M1)
    · filter_upwards [hmem] with r hr
      have hc : ContinuousOn (fun θ => g1 (r, θ)) (Set.Icc 0 (π / 3)) :=
        hg1_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨⟨hr.1.le, hr.2.le⟩, hθ⟩)
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hmem] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hM1 (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, Set.Ioc_subset_Icc_self hθ⟩
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hg1_at : ContinuousWithinAt g1 (Set.Icc 0 1 ×ˢ Set.Icc 0 (π / 3)) (1, θ) :=
        hg1_cont (1, θ) ⟨⟨zero_le_one, le_rfl⟩, Set.Ioc_subset_Icc_self hθ⟩
      have hpair : ContinuousWithinAt (fun r : ℝ => (r, θ)) (Set.Icc 0 1) 1 :=
        (continuous_id.prodMk continuous_const).continuousWithinAt
      have hc : ContinuousWithinAt (fun r : ℝ => g1 (r, θ)) (Set.Icc 0 1) 1 :=
        ContinuousWithinAt.comp (g := g1) hg1_at hpair (fun r hr => ⟨hr, Set.Ioc_subset_Icc_self hθ⟩)
      exact hc.tendsto.mono_left hle_nhds
  have hlim2 : Tendsto (radialF2 N) (𝓝[<] (1 : ℝ)) (𝓝 (radialF2 N 1)) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have hEq2 : radialF2 N = fun r => ∫ θ in Set.Ioc (π / 3) (π / 2), g2 (r, θ) := by
      funext r; exact intervalIntegral.integral_of_le (by linarith [pi_pos])
    rw [hEq2]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M2)
    · filter_upwards [hmem] with r hr
      have hc : ContinuousOn (fun θ => g2 (r, θ)) (Set.Icc (π / 3) (π / 2)) :=
        hg2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨⟨hr.1.le, hr.2.le⟩, hθ⟩)
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hmem] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hM2 (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, Set.Ioc_subset_Icc_self hθ⟩
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hg2_at : ContinuousWithinAt g2 (Set.Icc 0 1 ×ˢ Set.Icc (π / 3) (π / 2)) (1, θ) :=
        hg2_cont (1, θ) ⟨⟨zero_le_one, le_rfl⟩, Set.Ioc_subset_Icc_self hθ⟩
      have hpair : ContinuousWithinAt (fun r : ℝ => (r, θ)) (Set.Icc 0 1) 1 :=
        (continuous_id.prodMk continuous_const).continuousWithinAt
      have hc : ContinuousWithinAt (fun r : ℝ => g2 (r, θ)) (Set.Icc 0 1) 1 :=
        ContinuousWithinAt.comp (g := g2) hg2_at hpair (fun r hr => ⟨hr, Set.Ioc_subset_Icc_self hθ⟩)
      exact hc.tendsto.mono_left hle_nhds
  exact hlim1.add hlim2

/-- Dominated convergence for real-valued `tsum` along a filter. -/
private theorem tendsto_tsum_dom {f : ℝ → ℕ → ℝ} {g b : ℕ → ℝ} {l : Filter ℝ} [l.NeBot]
    (hb : Summable b) (hb_nn : ∀ m, 0 ≤ b m)
    (hlim : ∀ m, Tendsto (fun r => f r m) l (𝓝 (g m)))
    (hbd : ∀ᶠ r in l, ∀ m, |f r m| ≤ b m) :
    Tendsto (fun r => ∑' m, f r m) l (𝓝 (∑' m, g m)) := by
  have hg_bd : ∀ m, |g m| ≤ b m := fun m =>
    le_of_tendsto (hlim m).abs (hbd.mono fun r hr => hr m)
  have hg_sum : Summable g := Summable.of_norm_bounded hb (fun m => by simpa [Real.norm_eq_abs] using hg_bd m)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hb.hasSum.tendsto_sum_nat (ε / 4) (by positivity)).exists
  have htail_b : (∑' m : ℕ, b (m + K)) < ε / 4 := by
    have hsplit := hb.sum_add_tsum_nat_add K
    rw [Real.dist_eq] at hK
    have hnn : 0 ≤ ∑' m : ℕ, b (m + K) := tsum_nonneg (fun m => hb_nn (m + K))
    have hdiff : |(∑ m ∈ Finset.range K, b m) - ∑' m, b m| = ∑' m : ℕ, b (m + K) := by
      rw [← hsplit, show (∑ m ∈ Finset.range K, b m) - ((∑ m ∈ Finset.range K, b m) + ∑' m, b (m + K)) =
        -(∑' m, b (m + K)) by ring, abs_neg, abs_of_nonneg hnn]
    linarith only [hK, hdiff]
  have hfin_all : ∀ M : ℕ, Tendsto (fun r => ∑ m ∈ Finset.range M, (f r m - g m)) l (𝓝 0) := by
    intro M
    induction M with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using tendsto_const_nhds
    | succ J ih =>
      simp_rw [Finset.sum_range_succ]
      have hJ : Tendsto (fun r => f r J - g J) l (𝓝 0) := by
        have h := (hlim J).sub (tendsto_const_nhds (x := g J))
        rwa [sub_self] at h
      have hadd := ih.add hJ
      rwa [add_zero] at hadd
  have hfin := hfin_all K
  filter_upwards [hbd, Metric.tendsto_nhds.mp hfin (ε / 4) (by positivity)] with r hr hfin_r
  have hf_sum : Summable (f r) :=
    Summable.of_norm_bounded hb (fun m => by simpa [Real.norm_eq_abs] using hr m)
  have hsplit_f := hf_sum.sum_add_tsum_nat_add K
  have hsplit_g := hg_sum.sum_add_tsum_nat_add K
  have htail_f : |∑' m : ℕ, f r (m + K)| ≤ ∑' m : ℕ, b (m + K) := by
    have hsf := (summable_nat_add_iff K).mpr hf_sum
    have hsb := (summable_nat_add_iff K).mpr hb
    calc
      |∑' m : ℕ, f r (m + K)| ≤ ∑' m : ℕ, |f r (m + K)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsf.norm
      _ ≤ ∑' m : ℕ, b (m + K) := Summable.tsum_le_tsum (fun m => hr (m + K)) hsf.abs hsb
  have htail_g : |∑' m : ℕ, g (m + K)| ≤ ∑' m : ℕ, b (m + K) := by
    have hsg := (summable_nat_add_iff K).mpr hg_sum
    have hsb := (summable_nat_add_iff K).mpr hb
    calc
      |∑' m : ℕ, g (m + K)| ≤ ∑' m : ℕ, |g (m + K)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsg.norm
      _ ≤ ∑' m : ℕ, b (m + K) := Summable.tsum_le_tsum (fun m => hg_bd (m + K)) hsg.abs hsb
  rw [Real.dist_eq, sub_zero] at hfin_r
  rw [Real.dist_eq, ← hsplit_f, ← hsplit_g]
  have hrew : (∑ m ∈ Finset.range K, f r m + ∑' m, f r (m + K)) -
      (∑ m ∈ Finset.range K, g m + ∑' m, g (m + K)) =
      (∑ m ∈ Finset.range K, (f r m - g m)) + ((∑' m, f r (m + K)) - ∑' m, g (m + K)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have h1 := abs_add_le (∑ m ∈ Finset.range K, (f r m - g m)) ((∑' m, f r (m + K)) - ∑' m, g (m + K))
  have h2 := abs_sub (∑' m : ℕ, f r (m + K)) (∑' m : ℕ, g (m + K))
  linarith only [h1, h2, hfin_r, htail_f, htail_g, htail_b, hε]

/-- For `n = 6 * k` with `k ≥ 9`, `M (X^n + X + 1) > rho` strictly. -/
theorem trinom_gt_rho {k : ℕ} (hk : 9 ≤ k) : rho < M (trinom (6 * k)) := by
  set n : ℕ := 6 * k
  set N : ℕ := 2 * n - 1
  have hNge : 100 ≤ N := by omega
  have hNodd : N % 2 = 1 := by omega
  have hN6 : N % 6 = 5 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdiff_eq : Real.log (M (trinom n)) - Real.log rho =
      (2 / π) * (radialF1 N 1 + radialF2 N 1) := trinom_diff_eq (by omega)
  have hF_lim := radial_tendsto_one hN6
  let pair (m : ℕ) : ℝ :=
    (∫ θ in (0 : ℝ)..(π / 3), (2 * Real.cos θ)⁻¹ ^ (m + 1) * Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ)) +
    (∫ θ in (π / 3)..(π / 2), (2 * Real.cos θ) ^ (m + 1) * Real.cos ((((m + 1 : ℕ) * N : ℕ) : ℝ) * θ))
  let mainTerm (m : ℕ) : ℝ :=
    2 * √3 * (-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / (((m + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2)
  let term (m : ℕ) : ℝ := ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * pair m
  have herr : ∀ m : ℕ, |term m - mainTerm m| ≤ (25 / (N : ℝ) ^ 3) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hpb := fourier_pair_bound (l := m + 1) (N := N) (by omega) (by omega) hNodd hN6
    have heq_sub : term m - mainTerm m =
        ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) *
          (pair m - 2 * √3 * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2)) := by
      dsimp only [term, mainTerm, pair]
      field_simp [hNpos.ne', (Nat.cast_pos.mpr (Nat.succ_pos m)).ne']
    rw [heq_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    have hpb' : |pair m - 2 * √3 * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) /
        (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2)| ≤ 25 / (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3) := by
      simpa only [pair, Nat.cast_mul] using hpb
    calc
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) *
          |pair m - 2 * √3 * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2)|
        ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) * (25 / (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hpb' (by positivity)
      _ = (25 / (N : ℝ) ^ 3) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hterm_bd : ∀ m : ℕ, |term m| ≤ (2 * √3 / (N : ℝ) ^ 2 + 25 / (N : ℝ) ^ 3) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hm_bd : |mainTerm m| ≤ (2 * √3 / (N : ℝ) ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [mainTerm]
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2)]
      calc
        2 * √3 * |Real.cos (((m + 1 : ℕ) : ℝ) * π / 3)| / (((m + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2)
          ≤ 2 * √3 * 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) (by positivity)
        _ = (2 * √3 / (N : ℝ) ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
    have htri := abs_add_le (term m - mainTerm m) (mainTerm m)
    rw [sub_add_cancel] at htri
    linarith only [htri, herr m, hm_bd]
  have hseries_lim : Tendsto (fun r : ℝ => radialF1 N r + radialF2 N r) (𝓝[<] (1 : ℝ)) (𝓝 (∑' m : ℕ, term m)) := by
    have hdom : Summable (fun m : ℕ => (2 * √3 / (N : ℝ) ^ 2 + 25 / (N : ℝ) ^ 3) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
      tsum_inv_sq_le_two.1.mul_left _
    have hts : Tendsto (fun r : ℝ => ∑' m : ℕ, r ^ (m + 1) * term m) (𝓝[<] (1 : ℝ)) (𝓝 (∑' m : ℕ, term m)) := by
      refine tendsto_tsum_dom hdom (fun _ => by positivity) (fun m => ?_) ?_
      · have hpow : Tendsto (fun r : ℝ => r ^ (m + 1)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ (m + 1))) :=
          ((continuous_pow (m + 1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        rw [one_pow] at hpow
        have hmul := hpow.mul_const (term m)
        rw [one_mul] at hmul
        exact hmul
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr m
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
        calc
          r ^ (m + 1) * |term m| ≤ 1 * |term m| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (abs_nonneg _)
          _ = |term m| := one_mul _
          _ ≤ _ := hterm_bd m
    refine hts.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [radial_series_eq hr.1.le hr.2]
    apply tsum_congr; intro m; dsimp only [term, pair]; ring
  have hF1_eq : radialF1 N 1 + radialF2 N 1 = ∑' m : ℕ, term m := tendsto_nhds_unique hF_lim hseries_lim
  have hsum_main : Summable mainTerm := by
    have heq : mainTerm = fun m => (2 * √3 / (N : ℝ) ^ 2) *
        ((-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      funext m; dsimp only [mainTerm]; ring
    rw [heq]
    exact main_series_ge_half.1.mul_left _
  have hsum_err : Summable (fun m : ℕ => term m - mainTerm m) :=
    Summable.of_norm_bounded (tsum_inv_sq_le_two.1.mul_left (25 / (N : ℝ) ^ 3))
      (fun m => by simpa [Real.norm_eq_abs] using herr m)
  have hmain_ge : √3 / (N : ℝ) ^ 2 ≤ ∑' m : ℕ, mainTerm m := by
    have heq : mainTerm = fun m => (2 * √3 / (N : ℝ) ^ 2) *
        ((-1 : ℝ) ^ m * Real.cos (((m + 1 : ℕ) : ℝ) * π / 3) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      funext m; dsimp only [mainTerm]; ring
    rw [heq, tsum_mul_left]
    calc
      √3 / (N : ℝ) ^ 2 = (2 * √3 / (N : ℝ) ^ 2) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left main_series_ge_half.2 (by positivity)
  have herr_le : |∑' m : ℕ, (term m - mainTerm m)| ≤ 50 / (N : ℝ) ^ 3 := by
    calc
      |∑' m : ℕ, (term m - mainTerm m)| ≤ ∑' m : ℕ, |term m - mainTerm m| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_err.norm
      _ ≤ ∑' m : ℕ, (25 / (N : ℝ) ^ 3) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
        Summable.tsum_le_tsum herr hsum_err.abs (tsum_inv_sq_le_two.1.mul_left _)
      _ = (25 / (N : ℝ) ^ 3) * ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ (25 / (N : ℝ) ^ 3) * 2 := mul_le_mul_of_nonneg_left tsum_inv_sq_le_two.2 (by positivity)
      _ = 50 / (N : ℝ) ^ 3 := by ring
  have hsplit_tsum : (∑' m : ℕ, term m) = (∑' m : ℕ, mainTerm m) + ∑' m : ℕ, (term m - mainTerm m) := by
    rw [← hsum_main.tsum_add hsum_err]
    apply tsum_congr; intro m; ring
  have hF_pos : 0 < radialF1 N 1 + radialF2 N 1 := by
    rw [hF1_eq, hsplit_tsum]
    have hsqrt3 : (1 : ℝ) < √3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
    have h50 : 50 / (N : ℝ) ^ 3 < √3 / (N : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have h1 : 50 < √3 * (N : ℝ) := by nlinarith only [hsqrt3, hN100]
      nlinarith only [h1, hN2]
    have hab := (abs_le.mp herr_le).1
    linarith only [hmain_ge, hab, h50]
  have hlog_lt : Real.log rho < Real.log (M (trinom n)) := by
    have h2pi : 0 < 2 / π := by positivity
    nlinarith only [hdiff_eq, hF_pos, h2pi]
  have hrho_pos : 0 < rho := by unfold rho; exact exp_pos _
  have hM_pos : 0 < M (trinom n) := by
    unfold M
    have hne : (trinom n).map (Int.castRingHom ℂ) ≠ 0 := by
      have helig := trinom_eligible (n := n) (by omega) (by omega)
      intro hz
      exact helig.1.ne_zero
        (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using hz))
    exact Polynomial.mahlerMeasure_pos_of_ne_zero hne
  rwa [Real.log_lt_log_iff hrho_pos hM_pos] at hlog_lt

/-- Attainment of `rho`: `rho ∈ derivedSet spectrum`. -/
theorem rho_mem_derivedSet : rho ∈ derivedSet spectrum := by
  rw [cluster_iff]
  intro ε hε
  have hlim := Metric.tendsto_nhds.mp trinom_tendsto_rho ε hε
  obtain ⟨k, hk_lim, hk9⟩ := (hlim.and (eventually_ge_atTop 9)).exists
  have helig : eligible (trinom (6 * (k + 1))) :=
    trinom_eligible (by omega) (by omega)
  have hgt : rho < M (trinom (6 * (k + 1))) := trinom_gt_rho (by omega)
  refine ⟨trinom (6 * (k + 1)), helig.1, by simpa only [coeff_zero_eq_eval_zero] using helig.2.1,
    helig.2.2.1, helig.2.2.2, ?_⟩
  rw [Real.dist_eq] at hk_lim
  have H : 0 < |M (trinom (6 * (k + 1))) - rho| ∧ |M (trinom (6 * (k + 1))) - rho| < ε :=
    ⟨abs_pos.mpr (sub_ne_zero.mpr hgt.ne'), hk_lim⟩
  rw [root_formula] at H
  exact H

end FirstLimit
