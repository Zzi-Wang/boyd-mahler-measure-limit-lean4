module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Boyd.LowerBound.FirstLayer

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open Real Complex MeasureTheory Filter Topology UnitAddTorus Polynomial Manuscript.D23

namespace FirstLimit

/-!
# Clearing Intermediate Coefficients (`first_limit_initial.tex` Section 4)

Constructs rational disk maps `ϕ = (f - 1) / (M - f / M)` in the Wiener algebra `A⁺`
(reused in `Boyd/LowerBound/SecondCoefficient.lean`) and proves Draft 27 Lemma `le:inter`:
for every `1 ≤ k < j`, `layer F (j + k) - layer G (j + k) - d * layer G k = 0`.
-/

/-! ### 1. Elementary Real, Complex, and Probability-Space Helpers -/

/-- `exp (∫ g) ≤ ∫ exp ∘ g` on any probability space, proved via `1 + t ≤ exp t`. -/
lemma exp_integral_le_integral_exp {α : Type*} [MeasureSpace α]
    [IsProbabilityMeasure (volume : Measure α)]
    {g : α → ℝ} (hg : Integrable g volume)
    (hexp : Integrable (fun x => Real.exp (g x)) volume) :
    Real.exp (∫ x, g x) ≤ ∫ x, Real.exp (g x) := by
  set μ := ∫ x, g x
  have hpt : ∀ x, Real.exp μ * (1 + (g x - μ)) ≤ Real.exp (g x) := fun x => by
    have h1 := Real.add_one_le_exp (g x - μ)
    have h2 : Real.exp μ * Real.exp (g x - μ) = Real.exp (g x) := by
      rw [← Real.exp_add, add_sub_cancel]
    nlinarith [Real.exp_pos μ]
  have hint_lhs : Integrable (fun x => Real.exp μ * (1 + (g x - μ))) volume :=
    ((integrable_const (1 : ℝ)).add (hg.sub (integrable_const μ))).const_mul (Real.exp μ)
  have hmono := MeasureTheory.integral_mono hint_lhs hexp hpt
  have hlhs_val : (∫ x, Real.exp μ * (1 + (g x - μ))) = Real.exp μ := by
    rw [MeasureTheory.integral_const_mul]
    have h1 : (∫ x, (1 + (g x - μ))) = (∫ _ : α, (1 : ℝ)) + ∫ x, (g x - μ) :=
      MeasureTheory.integral_add (integrable_const (1 : ℝ)) (hg.sub (integrable_const μ))
    have h2 : (∫ x, (g x - μ)) = (∫ x, g x) - ∫ _ : α, μ :=
      MeasureTheory.integral_sub hg (integrable_const μ)
    rw [h1, h2, MeasureTheory.integral_const, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul, one_smul]
    dsimp only [μ]; ring
  linarith

/-- Cauchy-Schwarz inequality `∫ a * b ≤ √(∫ a^2) * √(∫ b^2)` for nonnegative functions. -/
lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasureSpace α]
    {a b : α → ℝ}
    (ha_nn : ∀ᵐ x, 0 ≤ a x) (hb_nn : ∀ᵐ x, 0 ≤ b x)
    (ha2 : Integrable (fun x => (a x) ^ 2) volume)
    (hb2 : Integrable (fun x => (b x) ^ 2) volume)
    (hab : Integrable (fun x => a x * b x) volume) :
    ∫ x, a x * b x ≤ √(∫ x, (a x) ^ 2) * √(∫ x, (b x) ^ 2) := by
  set A := √(∫ x, (a x) ^ 2)
  set B := √(∫ x, (b x) ^ 2)
  have hA2_nn : 0 ≤ ∫ x, (a x) ^ 2 := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hB2_nn : 0 ≤ ∫ x, (b x) ^ 2 := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hAsq : A ^ 2 = ∫ x, (a x) ^ 2 := Real.sq_sqrt hA2_nn
  have hBsq : B ^ 2 = ∫ x, (b x) ^ 2 := Real.sq_sqrt hB2_nn
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  by_cases hAB : 0 < A * B
  · have hpt : ∀ x, 2 * A * B * (a x * b x) ≤ B ^ 2 * (a x) ^ 2 + A ^ 2 * (b x) ^ 2 := fun x => by
      nlinarith [sq_nonneg (B * a x - A * b x)]
    have hsum_int : Integrable (fun x => B ^ 2 * (a x) ^ 2 + A ^ 2 * (b x) ^ 2) volume :=
      (ha2.const_mul (B ^ 2)).add (hb2.const_mul (A ^ 2))
    have hmono := MeasureTheory.integral_mono (hab.const_mul (2 * A * B)) hsum_int hpt
    have hadd : (∫ x, (B ^ 2 * (a x) ^ 2 + A ^ 2 * (b x) ^ 2)) =
        (∫ x, B ^ 2 * (a x) ^ 2) + ∫ x, A ^ 2 * (b x) ^ 2 :=
      MeasureTheory.integral_add (ha2.const_mul _) (hb2.const_mul _)
    rw [MeasureTheory.integral_const_mul, hadd,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← hAsq, ← hBsq] at hmono
    nlinarith
  · have hAB0 : A * B = 0 := le_antisymm (not_lt.mp hAB) (mul_nonneg hA_nn hB_nn)
    rw [hAB0]
    rcases mul_eq_zero.mp hAB0 with hA0 | hB0
    · have hInt0 : ∫ x, (a x) ^ 2 = 0 := by rw [← hAsq, hA0, zero_pow (by norm_num)]
      have ha_ae0 : (fun x => (a x) ^ 2) =ᵐ[volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ha2).mp hInt0
      have hab_ae0 : (fun x => a x * b x) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [ha_ae0, ha_nn, hb_nn] with x hx _ _
        simp only [Pi.zero_apply, sq_eq_zero_iff] at hx ⊢
        rw [hx, zero_mul]
      rw [MeasureTheory.integral_congr_ae hab_ae0, MeasureTheory.integral_zero]
    · have hInt0 : ∫ x, (b x) ^ 2 = 0 := by rw [← hBsq, hB0, zero_pow (by norm_num)]
      have hb_ae0 : (fun x => (b x) ^ 2) =ᵐ[volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hb2).mp hInt0
      have hab_ae0 : (fun x => a x * b x) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hb_ae0, ha_nn, hb_nn] with x hx _ _
        simp only [Pi.zero_apply, sq_eq_zero_iff] at hx ⊢
        rw [hx, mul_zero]
      rw [MeasureTheory.integral_congr_ae hab_ae0, MeasureTheory.integral_zero]

/-- Hyperbolic difference bound: `sinh (x + u) - sinh x ≤ u * cosh (x + u)` for `x, u ≥ 0`. -/
lemma sinh_add_sub_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    Real.sinh (x + u) - Real.sinh x ≤ u * Real.cosh (x + u) := by
  let f : ℝ → ℝ := fun t => t * Real.cosh (x + t) - Real.sinh (x + t) + Real.sinh x
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t * Real.sinh (x + t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => x + s) 1 t := (hasDerivAt_id t).const_add x
    have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (x + s)) (Real.sinh (x + t)) t := by
      have h := (Real.hasDerivAt_cosh (x + t)).comp t h1
      simpa only [Function.comp_def, mul_one] using h
    have hsinh : HasDerivAt (fun s : ℝ => Real.sinh (x + s)) (Real.cosh (x + t)) t := by
      have h := (Real.hasDerivAt_sinh (x + t)).comp t h1
      simpa only [Function.comp_def, mul_one] using h
    have hmul : HasDerivAt (fun s : ℝ => s * Real.cosh (x + s))
        (1 * Real.cosh (x + t) + t * Real.sinh (x + t)) t :=
      (hasDerivAt_id t).mul hcosh
    have hsub := (hmul.sub hsinh).add_const (Real.sinh x)
    convert hsub using 1; ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact ((continuous_id.mul (Real.continuous_cosh.comp (continuous_const.add continuous_id))).sub
        (Real.continuous_sinh.comp (continuous_const.add continuous_id))).add continuous_const
        |>.continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      rw [(hderiv t hmem).deriv]
      exact mul_nonneg hmem.1 (Real.sinh_nonneg_iff.mpr (by linarith [hmem.1]))
  have h0u := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp only [f] at h0u
  simp only [zero_mul, add_zero, zero_sub, neg_add_cancel] at h0u
  linarith

/-- Hyperbolic cosine shift bound: `cosh (x + u) ≤ exp u * cosh x` for `x, u ≥ 0`. -/
lemma cosh_add_le_exp_mul_cosh {x u : ℝ} (_hx : 0 ≤ x) (hu : 0 ≤ u) :
    Real.cosh (x + u) ≤ Real.exp u * Real.cosh x := by
  rw [Real.cosh_add]
  have hsinh_le : Real.sinh x ≤ Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  have hsinh_u : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
  have hcs : Real.cosh u + Real.sinh u = Real.exp u := Real.cosh_add_sinh u
  nlinarith [Real.cosh_pos x]

/-- Complex disk-automorphism contraction: for `M > 1`, `‖w‖ ≤ M` implies `‖w - 1‖ ≤ ‖M - w / M‖`. -/
lemma diskMap_norm_le {M : ℝ} (hM : 1 < M) {w : ℂ} (hw : ‖w‖ ≤ M) :
    ‖w - 1‖ ≤ ‖(M : ℂ) - w / (M : ℂ)‖ := by
  have hMpos : 0 < M := by linarith
  have hsq : ‖w - 1‖ ^ 2 ≤ ‖(M : ℂ) - w / (M : ℂ)‖ ^ 2 := by
    have h1 : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖(M : ℂ) - w / (M : ℂ)‖ ^ 2 = M ^ 2 - 2 * w.re + ‖w‖ ^ 2 / M ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hdiv_re : (w / (M : ℂ)).re = w.re / M := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
      have hdiv_im : (w / (M : ℂ)).im = w.im / M := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
        hdiv_re, hdiv_im]
      rw [Complex.sq_norm, Complex.normSq_apply]
      field_simp [hMpos.ne']; ring
    rw [h1, h2]
    have hdiff : (M ^ 2 - 2 * w.re + ‖w‖ ^ 2 / M ^ 2) - (‖w‖ ^ 2 - 2 * w.re + 1) =
        (M ^ 2 - ‖w‖ ^ 2) * (1 - 1 / M ^ 2) := by
      field_simp [hMpos.ne']; ring
    have hf1 : 0 ≤ M ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hf2 : 0 ≤ 1 - 1 / M ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    linarith [mul_nonneg hf1 hf2]
  nlinarith [norm_nonneg (w - 1), norm_nonneg ((M : ℂ) - w / (M : ℂ))]

/-! ### 2. Inverting Polynomials Without Roots in the Closed Unit Disk and Rational Disk Maps -/

/-- Any complex polynomial with no roots in `{z : ℂ | ‖z‖ ≤ 1}` has an absolutely summable
formal power series inverse in the Wiener algebra `A⁺`. -/
theorem invPoly_of_no_roots_closedBall (R : ℂ[X])
    (hR : ∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) :
    ∃ invR : ℕ → ℂ, Summable (fun n => ‖invR n‖) ∧ cprod (polySeq R) invR = polySeq 1 := by
  induction hn : R.natDegree generalizing R with
  | zero =>
    set c0 := R.coeff 0
    have hRc : R = C c0 := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hc0 : c0 ≠ 0 := by
      have := hR 0 (by simp)
      rwa [← Polynomial.coeff_zero_eq_eval_zero] at this
    refine ⟨polySeq (C c0⁻¹), summable_polySeq _, ?_⟩
    rw [cprod_polySeq_mul]
    congr 1
    rw [hRc, ← C_mul, mul_inv_cancel₀ hc0, map_one]
  | succ d ih =>
    have hdeg_ne : R.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root R hdeg_ne
    have hr_gt : 1 < ‖r‖ := by
      by_contra hle
      push Not at hle
      exact hR r hle hr
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hr_gt; linarith
    obtain ⟨Q, hRQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hRQ
      exact hR 0 (by simp) (by rw [hRQ, Polynomial.eval_zero])
    have hQ_deg : Q.natDegree = d := by
      have hnd : R.natDegree = (X - C r).natDegree + Q.natDegree := by
        rw [hRQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ_ne]
      rw [Polynomial.natDegree_X_sub_C] at hnd; omega
    have hQ_no : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0 := by
      intro z hz hQz
      exact hR z hz (by rw [hRQ, Polynomial.eval_mul, hQz, mul_zero])
    obtain ⟨invQ, hinvQ_sum, hinvQ_eq⟩ := ih Q hQ_no hQ_deg
    have hinv_norm : ‖r⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hr_gt
    let invL : ℕ → ℂ := fun n => (-r)⁻¹ * geomSeq r⁻¹ n
    have hinvL_sum : Summable (fun n => ‖invL n‖) := by
      have h1 := (summable_geomSeq hinv_norm).mul_left ‖(-r)⁻¹‖
      refine h1.congr fun n => ?_
      dsimp only [invL]; rw [norm_mul]
    have hlin_fac : X - C r = C (-r) * (1 - C r⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul,
        show (-r) * r⁻¹ = -1 by field_simp [hr_ne],
        map_neg, map_neg, map_one]
      ring
    have hinvL_eq : cprod (polySeq (X - C r)) invL = polySeq 1 := by
      rw [hlin_fac, ← cprod_polySeq_mul]
      change cprod (cprod (polySeq (C (-r))) (polySeq (1 - C r⁻¹ * X)))
        (fun n => (-r)⁻¹ * geomSeq r⁻¹ n) = polySeq 1
      rw [cprod_assoc, cprod_comm (polySeq (1 - C r⁻¹ * X)), cprod_const_mul,
        cprod_comm (geomSeq r⁻¹), cprod_one_sub_geomSeq]
      ext n
      unfold cprod polySeq
      rw [Finset.sum_eq_single 0]
      · simp only [Polynomial.coeff_C_zero, Nat.sub_zero, Polynomial.coeff_one]
        split_ifs <;> simp [hr_ne]
      · intro k _ hk; simp [Polynomial.coeff_C, hk]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    refine ⟨cprod invL invQ, summable_cprod hinvL_sum hinvQ_sum, ?_⟩
    rw [hRQ, ← cprod_polySeq_mul]
    calc cprod (cprod (polySeq (X - C r)) (polySeq Q)) (cprod invL invQ)
        = cprod (cprod (polySeq (X - C r)) invL) (cprod (polySeq Q) invQ) := by
          rw [cprod_assoc, ← cprod_assoc (polySeq Q), cprod_comm (polySeq Q) invL,
            cprod_assoc invL, ← cprod_assoc]
      _ = cprod (polySeq 1) (polySeq 1) := by rw [hinvL_eq, hinvQ_eq]
      _ = polySeq 1 := cprod_polySeq_one_left _

/-- Given a rational Wiener series `f` (`P_den * f = P_num`, `P_den(0) ≠ 0`, `f(0) = 1`)
with boundary bound `‖f(z)‖ ≤ M` (`M > 1`), constructs the rational disk map
`ϕ = (f - 1) / (M - f / M)` in the Wiener algebra `A⁺`. -/
theorem diskMap_exists {P_num P_den : ℂ[X]} {f : ℕ → ℂ} {M : ℝ}
    (hf_sum : Summable (fun n => ‖f n‖))
    (hPden0 : P_den.eval 0 ≠ 0)
    (hrel : cprod (polySeq P_den) f = polySeq P_num)
    (hf0 : f 0 = 1)
    (hM : 1 < M)
    (hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries f z‖ ≤ M) :
    ∃ ϕ : ℕ → ℂ,
      Summable (fun n => ‖ϕ n‖) ∧
      ϕ 0 = 0 ∧
      cprod (fun n => (M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n) ϕ =
        (fun n => f n - polySeq 1 n) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ((M : ℂ) - (1 / M : ℂ) * evalSeries f z) * evalSeries ϕ z = evalSeries f z - 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries ϕ z‖ ≤ 1) := by
  have hMpos : 0 < M := by linarith
  -- Step 1: Cancel `gcd(P_den, P_num)` so the reduced denominator `D` has no roots in `|z| ≤ 1`.
  let G_cd := EuclideanDomain.gcd P_den P_num
  obtain ⟨D, hD_eq⟩ := EuclideanDomain.gcd_dvd_left P_den P_num
  obtain ⟨N, hN_eq⟩ := EuclideanDomain.gcd_dvd_right P_den P_num
  have hG0 : G_cd.eval 0 ≠ 0 := by
    intro h0; exact hPden0 (by rw [hD_eq, Polynomial.eval_mul, h0, zero_mul])
  have hG_ne : G_cd ≠ 0 := fun h0 => hG0 (by rw [h0, Polynomial.eval_zero])
  have hD0 : D.eval 0 ≠ 0 := by
    intro h0; exact hPden0 (by rw [hD_eq, Polynomial.eval_mul, h0, mul_zero])
  have hDN_rel : cprod (polySeq D) f = polySeq N := by
    apply cprod_left_injective (show polySeq G_cd 0 ≠ 0 by
      simpa [polySeq, Polynomial.coeff_zero_eq_eval_zero] using hG0)
    rw [← cprod_assoc, cprod_polySeq_mul, ← hD_eq, hrel, hN_eq, cprod_polySeq_mul]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab P_den P_num
  have hcop : D * EuclideanDomain.gcdA P_den P_num + N * EuclideanDomain.gcdB P_den P_num = 1 := by
    apply mul_left_cancel₀ hG_ne
    calc G_cd * (D * EuclideanDomain.gcdA P_den P_num + N * EuclideanDomain.gcdB P_den P_num)
        = (G_cd * D) * EuclideanDomain.gcdA P_den P_num +
            (G_cd * N) * EuclideanDomain.gcdB P_den P_num := by ring
      _ = P_den * EuclideanDomain.gcdA P_den P_num +
            P_num * EuclideanDomain.gcdB P_den P_num := by rw [← hD_eq, ← hN_eq]
      _ = G_cd := hbez.symm
      _ = G_cd * 1 := (mul_one _).symm
  have hD_no_root : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0 := by
    intro z hz hDz
    have hev := congrArg (fun a => evalSeries a z) hDN_rel
    rw [evalSeries_cprod (summable_polySeq D) hf_sum hz, evalSeries_polySeq, evalSeries_polySeq,
      hDz, zero_mul] at hev
    have h1 := congrArg (fun P : ℂ[X] => P.eval z) hcop
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hDz, hev.symm,
      zero_mul, add_zero] at h1
    exact zero_ne_one h1
  -- Step 2: Maximum Modulus Principle gives `‖evalSeries f z‖ ≤ M` on `closedBall 0 1`.
  have hf_eq_rat : ∀ z : ℂ, ‖z‖ ≤ 1 → evalSeries f z = N.eval z / D.eval z := by
    intro z hz
    have hev := congrArg (fun a => evalSeries a z) hDN_rel
    rw [evalSeries_cprod (summable_polySeq D) hf_sum hz, evalSeries_polySeq, evalSeries_polySeq] at hev
    exact eq_div_of_mul_eq (hD_no_root z hz) (by rw [mul_comm]; exact hev)
  have hnorm_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖evalSeries f z‖ ≤ M := by
    intro z hz
    let qfun : ℂ → ℂ := fun w => N.eval w / D.eval w
    have hdiff : DiffContOnCl ℂ qfun (Metric.ball (0 : ℂ) 1) := by
      refine ⟨?_, ?_⟩
      · intro w hw
        have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        exact ((N.differentiableAt).div (D.differentiableAt) (hD_no_root w hw')).differentiableWithinAt
      · intro w hw
        rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hw
        exact ((N.continuous.continuousAt).div (D.continuous.continuousAt)
          (hD_no_root w hw)).continuousWithinAt
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖qfun w‖ ≤ M := by
      intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
      rw [show qfun w = evalSeries f w from (hf_eq_rat w hw.le).symm]
      exact hnorm w hw
    have hmem_cl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]; exact hz
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront hmem_cl
    rwa [show qfun z = evalSeries f z from (hf_eq_rat z hz).symm] at hle
  -- Step 3: Invert `R = C M * D - C (1 / M) * N` which has no roots on `closedBall 0 1`.
  let R : ℂ[X] := C (M : ℂ) * D - C (1 / M : ℂ) * N
  have hR_no_root : ∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0 := by
    intro z hz hRz
    have hDz := hD_no_root z hz
    have hNz : N.eval z = D.eval z * evalSeries f z := by
      rw [hf_eq_rat z hz, mul_div_cancel₀ _ hDz]
    have hfac : R.eval z = D.eval z * ((M : ℂ) - (1 / M : ℂ) * evalSeries f z) := by
      dsimp only [R]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hNz]; ring
    rw [hfac] at hRz
    have hzero : (M : ℂ) - (1 / M : ℂ) * evalSeries f z = 0 :=
      (mul_eq_zero.mp hRz).resolve_left hDz
    have heq : (M : ℂ) = (1 / M : ℂ) * evalSeries f z := sub_eq_zero.mp hzero
    have hnorm_eq := congrArg norm heq
    rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le, norm_mul, one_div, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hMpos.le] at hnorm_eq
    have hbd : M⁻¹ * ‖evalSeries f z‖ ≤ 1 := by
      calc M⁻¹ * ‖evalSeries f z‖ ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hnorm_disk z hz) (inv_nonneg.mpr hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    linarith
  obtain ⟨invR, hinvR_sum, hinvR_eq⟩ := invPoly_of_no_roots_closedBall R hR_no_root
  -- Step 4: Define `ϕ = (N - D) * invR` and verify all properties.
  let ϕ : ℕ → ℂ := cprod (polySeq (N - D)) invR
  have hϕ_sum : Summable (fun n => ‖ϕ n‖) := summable_cprod (summable_polySeq _) hinvR_sum
  have hR_cprod : polySeq R = cprod (polySeq D) (fun n => (M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n) := by
    rw [cprod_sub_right, cprod_comm (polySeq D), cprod_const_mul, cprod_comm (polySeq 1),
      cprod_polySeq_one_right, cprod_comm (polySeq D), cprod_const_mul, cprod_comm f, hDN_rel]
    ext n
    simp [R, polySeq]
  have hND_cprod : polySeq (N - D) = cprod (polySeq D) (fun n => f n - polySeq 1 n) := by
    rw [cprod_sub_right, hDN_rel, cprod_polySeq_one_right]
    ext n; simp [polySeq]
  have hϕ_rel : cprod (fun n => (M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n) ϕ =
      fun n => f n - polySeq 1 n := by
    apply cprod_left_injective (show polySeq D 0 ≠ 0 by
      simpa [polySeq, Polynomial.coeff_zero_eq_eval_zero] using hD0)
    rw [← cprod_assoc, ← hR_cprod, ← hND_cprod]
    dsimp only [ϕ]
    rw [← cprod_assoc, cprod_comm (polySeq R), cprod_assoc, hinvR_eq,
      cprod_polySeq_one_right]
  have hϕ0 : ϕ 0 = 0 := by
    have h0 := congrFun hϕ_rel 0
    rw [cprod_zero_at_zero] at h0
    simp only [polySeq, Polynomial.coeff_one, ite_true, mul_one, hf0, sub_self] at h0
    have hcoeff_ne : (M : ℂ) - (1 / M : ℂ) ≠ 0 := by
      rw [show (1 / M : ℂ) = ((1 / M : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sub,
        Complex.ofReal_ne_zero]
      have : 1 / M < 1 := by rw [div_lt_one hMpos]; exact hM
      linarith
    exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
  have hϕ_eval : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ((M : ℂ) - (1 / M : ℂ) * evalSeries f z) * evalSeries ϕ z = evalSeries f z - 1 := by
    intro z hz
    have hlin_sum : Summable (fun n => ‖(M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n‖) := by
      have h1 : Summable (fun n => ‖(M : ℂ) * polySeq 1 n‖) :=
        ((summable_polySeq 1).mul_left ‖(M : ℂ)‖).congr fun n => (norm_mul _ _).symm
      have h2 : Summable (fun n => ‖(1 / M : ℂ) * f n‖) :=
        (hf_sum.mul_left ‖(1 / M : ℂ)‖).congr fun n => (norm_mul _ _).symm
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) (h1.add h2)
    have hev := congrArg (fun a => evalSeries a z) hϕ_rel
    rw [evalSeries_cprod hlin_sum hϕ_sum hz] at hev
    have hlhs : evalSeries (fun n => (M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n) z =
        (M : ℂ) - (1 / M : ℂ) * evalSeries f z := by
      unfold evalSeries
      have hs1 : Summable (fun n => (M : ℂ) * polySeq 1 n * z ^ n) := by
        refine (summable_term_of_norm_le_one (summable_polySeq 1) hz).mul_left ‖(M : ℂ)‖ |>.of_norm_bounded ?_
        intro n; rw [mul_assoc, norm_mul]
      have hs2 : Summable (fun n => (1 / M : ℂ) * f n * z ^ n) := by
        refine (summable_term_of_norm_le_one hf_sum hz).mul_left ‖(1 / M : ℂ)‖ |>.of_norm_bounded ?_
        intro n; rw [mul_assoc, norm_mul]
      have hsub_fn : (fun n => ((M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n) * z ^ n) =
          fun n => (M : ℂ) * polySeq 1 n * z ^ n - (1 / M : ℂ) * f n * z ^ n := by
        ext n; ring
      rw [hsub_fn, hs1.tsum_sub hs2]
      have hm1 : (∑' n, (M : ℂ) * polySeq 1 n * z ^ n) = (M : ℂ) := by
        have h1 : (fun n => (M : ℂ) * polySeq 1 n * z ^ n) = fun n => (M : ℂ) * (polySeq 1 n * z ^ n) := by
          ext n; ring
        rw [h1, tsum_mul_left]
        change (M : ℂ) * evalSeries (polySeq 1) z = (M : ℂ)
        rw [evalSeries_polySeq, Polynomial.eval_one, mul_one]
      have hm2 : (∑' n, (1 / M : ℂ) * f n * z ^ n) = (1 / M : ℂ) * ∑' n, f n * z ^ n := by
        have h2 : (fun n => (1 / M : ℂ) * f n * z ^ n) = fun n => (1 / M : ℂ) * (f n * z ^ n) := by
          ext n; ring
        rw [h2, tsum_mul_left]
      rw [hm1, hm2]
    have hrhs : evalSeries (fun n => f n - polySeq 1 n) z = evalSeries f z - 1 := by
      unfold evalSeries
      have hs1 := (summable_term_of_norm_le_one hf_sum hz).of_norm
      have hs2 := (summable_term_of_norm_le_one (summable_polySeq 1) hz).of_norm
      have hsub_fn : (fun n => (f n - polySeq 1 n) * z ^ n) =
          fun n => f n * z ^ n - polySeq 1 n * z ^ n := by ext n; ring
      rw [hsub_fn, hs1.tsum_sub hs2]
      change evalSeries f z - evalSeries (polySeq 1) z = evalSeries f z - 1
      rw [evalSeries_polySeq, Polynomial.eval_one]
    rw [hlhs, hrhs] at hev
    exact hev
  have hϕ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries ϕ z‖ ≤ 1 := by
    intro z hz
    have hev := hϕ_eval z hz.le
    have hden_pos : 0 < ‖(M : ℂ) - (1 / M : ℂ) * evalSeries f z‖ := by
      have h1 : ‖(1 / M : ℂ) * evalSeries f z‖ ≤ 1 := by
        rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
        calc M⁻¹ * ‖evalSeries f z‖ ≤ M⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hnorm z hz) (inv_nonneg.mpr hMpos.le)
          _ = 1 := inv_mul_cancel₀ hMpos.ne'
      have h2 := norm_sub_norm_le (M : ℂ) ((1 / M : ℂ) * evalSeries f z)
      rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le] at h2
      linarith
    have hmul_norm := congrArg norm hev
    rw [norm_mul] at hmul_norm
    have hle := diskMap_norm_le hM (hnorm z hz)
    have hdiv_eq : (1 / M : ℂ) * evalSeries f z = evalSeries f z / (M : ℂ) := by ring
    rw [hdiv_eq] at hmul_norm hden_pos
    nlinarith
  exact ⟨ϕ, hϕ_sum, hϕ0, hϕ_rel, hϕ_eval, hϕ_norm⟩

/-- Rearrangement of the disk-map relation `(M - f / M) * ϕ = f - 1` into
`(1 + (1 / M) * ϕ) * f = 1 + M * ϕ`. -/
lemma diskMap_cprod_rearrange {f ϕ : ℕ → ℂ} {M : ℝ}
    (hrel : cprod (fun n => (M : ℂ) * polySeq 1 n - (1 / M : ℂ) * f n) ϕ =
      fun n => f n - polySeq 1 n) :
    cprod (fun n => polySeq 1 n + (1 / M : ℂ) * ϕ n) f =
      fun n => polySeq 1 n + (M : ℂ) * ϕ n := by
  have hexp : (fun n => (M : ℂ) * ϕ n - (1 / M : ℂ) * cprod f ϕ n) =
      fun n => f n - polySeq 1 n := by
    rw [← hrel]
    conv_rhs =>
      rw [cprod_comm _ ϕ, cprod_sub_right, cprod_comm ϕ, cprod_const_mul,
        cprod_polySeq_one_left, cprod_comm ϕ, cprod_const_mul]
  ext n
  have hn := congrFun hexp n
  have hlhs : cprod (fun k => polySeq 1 k + (1 / M : ℂ) * ϕ k) f n =
      f n + (1 / M : ℂ) * cprod f ϕ n := by
    rw [cprod_comm _ f, cprod_add_right, cprod_polySeq_one_right, cprod_comm f,
      cprod_const_mul, cprod_comm ϕ f]
  rw [hlhs]
  linear_combination -hn

/-- Formal complex power series quotient `q` solving `cprod g q = num` when `g 0 = 1`. -/
def formalQuotC (g num : ℕ → ℂ) : ℕ → ℂ
  | n => num n - ∑ k ∈ Finset.Ico 1 (n + 1),
      if _h : 1 ≤ k ∧ k ≤ n then g k * formalQuotC g num (n - k) else 0
termination_by n => n
decreasing_by omega

lemma formalQuotC_cprod {g num : ℕ → ℂ} (hg0 : g 0 = 1) :
    cprod g (formalQuotC g num) = num := by
  ext n
  have hdef : formalQuotC g num n =
      num n - ∑ k ∈ Finset.Ico 1 (n + 1), g k * formalQuotC g num (n - k) := by
    conv_lhs => rw [formalQuotC]
    refine congrArg (num n - ·) (Finset.sum_congr rfl fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    exact dite_eq_left ⟨hk'.1, by omega⟩
  unfold cprod
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
    Nat.sub_zero, hg0, one_mul, hdef]
  ring

/-- Expansion of `cprod (1 + a * u) (1 + b * v)` when `a * b = 1`. -/
private lemma cprod_one_add_mul_one_add {a b : ℂ} (hab : a * b = 1) (u v : ℕ → ℂ) (n : ℕ) :
    cprod (fun i => polySeq 1 i + a * u i) (fun i => polySeq 1 i + b * v i) n =
      polySeq 1 n + b * v n + a * u n + cprod u v n := by
  have h0 : cprod (polySeq 1) (polySeq 1) n = polySeq 1 n := congrFun (cprod_polySeq_one_left _) n
  have h1 : cprod (polySeq 1) v n = v n := congrFun (cprod_polySeq_one_left _) n
  have h2 : cprod u (polySeq 1) n = u n := congrFun (cprod_polySeq_one_right _) n
  unfold cprod at h0 h1 h2 ⊢
  have hexp : ∑ k ∈ Finset.range (n + 1),
      (polySeq 1 k + a * u k) * (polySeq 1 (n - k) + b * v (n - k)) =
      (∑ k ∈ Finset.range (n + 1), polySeq 1 k * polySeq 1 (n - k)) +
      b * (∑ k ∈ Finset.range (n + 1), polySeq 1 k * v (n - k)) +
      a * (∑ k ∈ Finset.range (n + 1), u k * polySeq 1 (n - k)) +
      (a * b) * (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, h0, h1, h2, hab, one_mul]

/-! ### 3. Fiberwise Intermediate Coefficient Bound (`first_limit_initial.tex` Proof of Lemma `le:inter`) -/

/-- Pure real hyperbolic reduction for `fiber_inter_coeff_bound`. -/
private lemma inter_hyperbolic_bound {p_y u_y s_y c_y a_y δ_y E_norm : ℝ}
    (hp_pos : 0 < p_y) (hu_nn : 0 ≤ u_y) (hs_pos : 0 < s_y) (hc_ge1 : 1 ≤ c_y)
    (hp_le_s : p_y ≤ s_y) (ha_nn : 0 ≤ a_y) (ha_le1 : a_y ≤ 1)
    (ha_eq : a_y = p_y / s_y) (hδ_sq : δ_y ^ 2 = 1 - a_y ^ 2)
    (hs_eq : s_y = Real.sinh (Real.arsinh p_y + u_y))
    (hc_eq : c_y = Real.cosh (Real.arsinh p_y + u_y))
    (hE_step1 : E_norm ≤ 4 * s_y * (δ_y ^ 2 + 2 * c_y * a_y * δ_y)) :
    E_norm ≤ 8 * Real.exp (3 * u_y / 2) * √(1 + p_y ^ 2) * √u_y *
      (√u_y + √(2 * p_y * √(1 + p_y ^ 2))) := by
  set x_y := Real.arsinh p_y
  set cx_y := √(1 + p_y ^ 2)
  have hx_nn : 0 ≤ x_y := Real.arsinh_nonneg_iff.mpr hp_pos.le
  have hsp : s_y - p_y ≤ u_y * c_y := by
    have h1 := sinh_add_sub_le hx_nn hu_nn
    rw [← hs_eq, ← hc_eq, Real.sinh_arsinh] at h1
    exact h1
  have hsδ2 : s_y * δ_y ^ 2 ≤ 2 * u_y * c_y := by
    have hid : s_y * δ_y ^ 2 = (s_y - p_y) * (1 + a_y) := by
      rw [hδ_sq, ha_eq]; field_simp [hs_pos.ne']; ring
    rw [hid]
    nlinarith only [hsp, ha_le1, sub_nonneg.mpr hp_le_s]
  have hpδ_sq : (s_y * a_y * δ_y) ^ 2 ≤ 2 * p_y * u_y * c_y := by
    have hsa : s_y * a_y = p_y := by rw [ha_eq]; field_simp [hs_pos.ne']
    rw [hsa, mul_pow, hδ_sq]
    have hid : p_y ^ 2 * (1 - a_y ^ 2) = p_y * a_y * (1 + a_y) * (s_y - p_y) := by
      rw [ha_eq]; field_simp [hs_pos.ne']; ring
    rw [hid]
    have hpa : p_y * a_y * (1 + a_y) ≤ 2 * p_y := by
      have ha2 : a_y * (1 + a_y) ≤ 2 := by nlinarith only [ha_nn, ha_le1]
      have := mul_le_mul_of_nonneg_left ha2 hp_pos.le
      linarith only [this]
    nlinarith only [hpa, hsp, hp_pos, sub_nonneg.mpr hp_le_s]
  have hpδ : s_y * a_y * δ_y ≤ √u_y * √(2 * p_y * c_y) := by
    rw [← Real.sqrt_mul hu_nn, show u_y * (2 * p_y * c_y) = 2 * p_y * u_y * c_y by ring]
    exact Real.le_sqrt_of_sq_le hpδ_sq
  have hE_step2 : E_norm ≤ 8 * c_y * √u_y * (√u_y + √(2 * p_y * c_y)) := by
    have hsu : u_y = √u_y * √u_y := (Real.mul_self_sqrt hu_nn).symm
    have h1 : 4 * s_y * (δ_y ^ 2 + 2 * c_y * a_y * δ_y) =
        4 * (s_y * δ_y ^ 2) + 8 * c_y * (s_y * a_y * δ_y) := by ring
    have h2 : 8 * c_y * (s_y * a_y * δ_y) ≤ 8 * c_y * (√u_y * √(2 * p_y * c_y)) :=
      mul_le_mul_of_nonneg_left hpδ (by linarith only [hc_ge1])
    have h3 : 4 * (2 * u_y * c_y) + 8 * c_y * (√u_y * √(2 * p_y * c_y)) =
        8 * c_y * √u_y * (√u_y + √(2 * p_y * c_y)) := by
      have h4 : 8 * (√u_y * √u_y) * c_y + 8 * c_y * (√u_y * √(2 * p_y * c_y)) =
          8 * c_y * √u_y * (√u_y + √(2 * p_y * c_y)) := by ring
      rw [← hsu] at h4
      linarith only [h4]
    linarith only [hE_step1, h1, hsδ2, h2, h3]
  have hc_le : c_y ≤ Real.exp u_y * cx_y := by
    have h1 := cosh_add_le_exp_mul_cosh hx_nn hu_nn
    have hcx_eq : Real.cosh x_y = cx_y := by
      dsimp only [x_y, cx_y]; rw [Real.cosh_arsinh, add_comm]
    rw [← hc_eq, hcx_eq] at h1
    exact h1
  have hsqrt_c : √(2 * p_y * c_y) ≤ Real.exp (u_y / 2) * √(2 * p_y * cx_y) := by
    have h1 : 2 * p_y * c_y ≤ Real.exp u_y * (2 * p_y * cx_y) := by nlinarith only [hc_le, hp_pos]
    have h2 : √(2 * p_y * c_y) ≤ √(Real.exp u_y * (2 * p_y * cx_y)) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (Real.exp_nonneg _)] at h2
    have hsq_exp : √(Real.exp u_y) = Real.exp (u_y / 2) := by
      conv_lhs => rw [show u_y = u_y / 2 + u_y / 2 by ring, Real.exp_add]
      exact Real.sqrt_mul_self (Real.exp_nonneg _)
    rwa [hsq_exp] at h2
  have hexp_ge1 : 1 ≤ Real.exp (u_y / 2) := Real.one_le_exp (by linarith only [hu_nn])
  have hexp_32 : Real.exp u_y * Real.exp (u_y / 2) = Real.exp (3 * u_y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbracket : √u_y + √(2 * p_y * c_y) ≤ Real.exp (u_y / 2) * (√u_y + √(2 * p_y * cx_y)) := by
    nlinarith only [hsqrt_c, hexp_ge1, Real.sqrt_nonneg u_y]
  calc E_norm ≤ 8 * c_y * √u_y * (√u_y + √(2 * p_y * c_y)) := hE_step2
    _ ≤ 8 * (Real.exp u_y * cx_y) * √u_y *
          (Real.exp (u_y / 2) * (√u_y + √(2 * p_y * cx_y))) := by
        have hA : 8 * c_y * √u_y ≤ 8 * (Real.exp u_y * cx_y) * √u_y := by
          have := mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg u_y)
          linarith only [this]
        exact mul_le_mul hA hbracket (by positivity) (by positivity)
    _ = 8 * Real.exp (3 * u_y / 2) * cx_y * √u_y * (√u_y + √(2 * p_y * cx_y)) := by
        rw [← hexp_32]; ring

/-- Fiberwise bound on the first nonzero intermediate quotient coefficient `E = q_{j + k}`
(`1 ≤ k < j`): `‖E‖ ≤ 8 * exp (3 * u / 2) * c_x * √u * (√u + √(2 * p * c_x))`. -/
lemma fiber_inter_coeff_bound {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k < j)
    {P Q : ℂ[X]} (hP0 : P.coeff 0 ≠ 0)
    (hPQ_lt : ∀ i < j, P.coeff i = Q.coeff i)
    (hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖)
    {d_val E_val : ℂ}
    (hd_eq : P.coeff j - Q.coeff j = P.coeff 0 * d_val)
    (hd_ne : d_val ≠ 0)
    (hinter_zero : ∀ i, 1 ≤ i → i < k →
      P.coeff (j + i) - Q.coeff (j + i) - d_val * Q.coeff i = 0)
    (hE_eq : P.coeff (j + k) - Q.coeff (j + k) - d_val * Q.coeff k = P.coeff 0 * E_val) :
    let m_y := Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖
    let p_y := ‖d_val‖ / 4
    let x_y := Real.arsinh p_y
    let u_y := m_y - x_y
    let cx_y := √(1 + p_y ^ 2)
    0 ≤ u_y ∧
    ‖E_val‖ ≤ 8 * Real.exp (3 * u_y / 2) * cx_y * √u_y * (√u_y + √(2 * p_y * cx_y)) := by
  intro m_y p_y x_y u_y cx_y
  have hP_ne : P ≠ 0 := fun h0 => hP0 (by rw [h0, Polynomial.coeff_zero])
  have hQ0 : Q.coeff 0 = P.coeff 0 := (hPQ_lt 0 (by omega)).symm
  have hQ_ne : Q ≠ 0 := fun h0 => hP0 (by rw [← hQ0, h0, Polynomial.coeff_zero])
  obtain ⟨hF, hG, hhF_sum, hhG_sum, hWf, hWg, hhF0, hhG0, hhF_norm, hhG_norm, hcross, _⟩ :=
    blaschke_pair hP_ne (fun z hz => (hPQ_norm z hz).symm)
  set W := reflectPoly P
  have hW0_ne : W.eval 0 ≠ 0 := reflectPoly_eval_zero_ne_zero hP_ne
  have hM_pos : 0 < P.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hP_ne
  have hA_pos : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr hP0
  -- Normalize `f = hF / A`, `g = hG / A`.
  let A0 : ℂ := P.coeff 0
  let f : ℕ → ℂ := fun n => hF n / A0
  let g : ℕ → ℂ := fun n => hG n / A0
  have hf_sum : Summable (fun n => ‖f n‖) := by
    have h1 := hhF_sum.mul_right ‖A0‖⁻¹
    refine h1.congr fun n => ?_
    dsimp only [f]; rw [norm_div, div_eq_mul_inv]
  have hg_sum : Summable (fun n => ‖g n‖) := by
    have h1 := hhG_sum.mul_right ‖A0‖⁻¹
    refine h1.congr fun n => ?_
    dsimp only [g]; rw [norm_div, div_eq_mul_inv]
  have hf0 : f 0 = 1 := by
    dsimp only [f, A0]; rw [hhF0, ← Polynomial.coeff_zero_eq_eval_zero, div_self hP0]
  have hg0 : g 0 = 1 := by
    dsimp only [g, A0]; rw [hhG0, ← Polynomial.coeff_zero_eq_eval_zero, hQ0, div_self hP0]
  set M := P.mahlerMeasure / ‖A0‖
  have hM_val_pos : 0 < M := div_pos hM_pos hA_pos
  have hf_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries f z‖ = M := by
    intro z hz
    have hev : evalSeries f z = evalSeries hF z / A0 := by
      unfold evalSeries f
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
      rw [tsum_mul_right]
    rw [hev, norm_div, hhF_norm z hz]
  have hg_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries g z‖ = M := by
    intro z hz
    have hev : evalSeries g z = evalSeries hG z / A0 := by
      unfold evalSeries g
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
      rw [tsum_mul_right]
    rw [hev, norm_div, hhG_norm z hz]
  -- Check `f_i = g_i` for `i < j` and `f_j - g_j = d_val`.
  have hWf_norm : cprod (polySeq W) f = polySeq (C (W.eval 0 / A0) * P) := by
    have h1 : f = fun n => A0⁻¹ * hF n := by ext n; simp [f, div_eq_mul_inv, mul_comm]
    rw [h1, cprod_comm, cprod_const_mul, cprod_comm, hWf]
    ext n; simp [polySeq]; ring
  have hWg_norm : cprod (polySeq W) g = polySeq (C (W.eval 0 / A0) * Q) := by
    have h1 : g = fun n => A0⁻¹ * hG n := by ext n; simp [g, div_eq_mul_inv, mul_comm]
    rw [h1, cprod_comm, cprod_const_mul, cprod_comm, hWg]
    ext n; simp [polySeq]; ring
  have hfg_diff : cprod (polySeq W) (fun n => f n - g n) =
      polySeq (C (W.eval 0 / A0) * (P - Q)) := by
    rw [cprod_sub_right, hWf_norm, hWg_norm]
    ext n; simp [polySeq]; ring
  have hW_c0 : polySeq W 0 ≠ 0 := by simpa [polySeq, Polynomial.coeff_zero_eq_eval_zero] using hW0_ne
  have hfirst := cprod_first_coeff hW_c0 hfg_diff (j := j) (fun n hn => by
    simp [polySeq, hPQ_lt n hn])
  have hfg_j : f j - g j = d_val := by
    have h2 := hfirst.2
    simp only [polySeq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub] at h2
    rw [hd_eq] at h2
    have hA0_ne : A0 ≠ 0 := hP0
    have hfac : W.eval 0 / A0 * (A0 * d_val) = W.eval 0 * d_val := by field_simp [hA0_ne]
    rw [hfac] at h2
    exact mul_left_cancel₀ hW0_ne h2
  -- Show `p_y ≤ sinh m_y`, hence `0 ≤ u_y` and `1 < M`.
  have hp_pos : 0 < p_y := div_pos (norm_pos_iff.mpr hd_ne) (by norm_num)
  have hf_wiener := wiener_coeff_bound hf_sum hM_val_pos (fun z hz => (hf_norm z hz).le) (by omega : 1 ≤ j)
  have hg_wiener := wiener_coeff_bound hg_sum hM_val_pos (fun z hz => (hg_norm z hz).le) (by omega : 1 ≤ j)
  rw [hf0, norm_one, one_pow] at hf_wiener
  rw [hg0, norm_one, one_pow] at hg_wiener
  have hm_eq : Real.exp m_y = M := by
    dsimp only [m_y, M, A0]
    rw [Real.exp_sub, Real.exp_log hM_pos, Real.exp_log hA_pos]
  have hm_neg : Real.exp (-m_y) = 1 / M := by
    rw [Real.exp_neg, hm_eq, one_div]
  set s_y := Real.sinh m_y
  set c_y := Real.cosh m_y
  have hs_eq : s_y = (M - 1 / M) / 2 := by
    dsimp only [s_y]; rw [Real.sinh_eq, hm_eq, hm_neg]
  have hc_eq : c_y = (M + 1 / M) / 2 := by
    dsimp only [c_y]; rw [Real.cosh_eq, hm_eq, hm_neg]
  have hp_le_s : p_y ≤ s_y := by
    have htri : ‖d_val‖ ≤ 2 * (M - 1 / M) := by
      rw [← hfg_j]
      calc ‖f j - g j‖ ≤ ‖f j‖ + ‖g j‖ := norm_sub_le _ _
        _ ≤ (M - 1 / M) + (M - 1 / M) := add_le_add hf_wiener hg_wiener
        _ = 2 * (M - 1 / M) := by ring
    dsimp only [p_y]; linarith
  have hs_pos : 0 < s_y := lt_of_lt_of_le hp_pos hp_le_s
  have hm_pos : 0 < m_y := Real.sinh_pos_iff.mp hs_pos
  have hM_gt1 : 1 < M := by rw [← hm_eq]; exact Real.one_lt_exp_iff.mpr hm_pos
  have hx_le_m : x_y ≤ m_y := by
    dsimp only [x_y]
    rw [← Real.arsinh_sinh m_y]
    exact Real.arsinh_strictMono.monotone hp_le_s
  have hu_nn : 0 ≤ u_y := sub_nonneg.mpr hx_le_m
  refine ⟨hu_nn, ?_⟩
  -- Construct disk maps `ϕ, ψ` for `f, g`.
  obtain ⟨ϕ, hϕ_sum, hϕ0, hϕ_rel, hϕ_eval, hϕ_norm⟩ :=
    diskMap_exists hf_sum hW0_ne hWf_norm hf0 hM_gt1 (fun z hz => (hf_norm z hz).le)
  obtain ⟨ψ, hψ_sum, hψ0, hψ_rel, hψ_eval, hψ_norm⟩ :=
    diskMap_exists hg_sum hW0_ne hWg_norm hg0 hM_gt1 (fun z hz => (hg_norm z hz).le)
  -- Construct formal quotient `q = f / g - 1` (`cprod g q = f - g`, `cprod (polySeq Q) q = polySeq (P - Q)`).
  let q : ℕ → ℂ := formalQuotC g (fun n => f n - g n)
  have hq_cprod : cprod g q = fun n => f n - g n := formalQuotC_cprod hg0
  have hq_PQ : cprod (polySeq Q) q = polySeq (P - Q) := by
    have hcross_fg : cprod f (polySeq Q) = cprod g (polySeq P) := by
      have h1 : f = fun n => A0⁻¹ * hF n := by ext n; simp [f, div_eq_mul_inv, mul_comm]
      have h2 : g = fun n => A0⁻¹ * hG n := by ext n; simp [g, div_eq_mul_inv, mul_comm]
      rw [h1, h2, cprod_const_mul, cprod_const_mul, hcross]
    apply cprod_left_injective (show g 0 ≠ 0 by rw [hg0]; exact one_ne_zero)
    rw [← cprod_assoc, cprod_comm g (polySeq Q), cprod_assoc, hq_cprod,
      cprod_sub_right, cprod_comm (polySeq Q) f, hcross_fg, cprod_comm (polySeq Q) g,
      ← cprod_sub_right]
    congr 1
  -- Extract coefficients of `q`: `q n = 0` for `n < j`, `q j = d_val`, `q (j + i) = 0` for `1 ≤ i < k`, `q (j + k) = E_val`.
  have hQ_c0 : polySeq Q 0 ≠ 0 := by
    change Q.coeff 0 ≠ 0; rw [hQ0]; exact hP0
  have hq_first := cprod_first_coeff hQ_c0 hq_PQ (j := j) (fun n hn => by
    simp [polySeq, hPQ_lt n hn])
  have hq_lt : ∀ n < j, q n = 0 := hq_first.1
  have hq_j : q j = d_val := by
    have h2 := hq_first.2
    simp only [polySeq, Polynomial.coeff_sub, hQ0] at h2
    rw [hd_eq] at h2
    exact mul_left_cancel₀ hP0 h2
  have hq_mid : ∀ i, 1 ≤ i → i < k → q (j + i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi1 hik
      have hn := congrFun hq_PQ (j + i)
      simp only [cprod, polySeq, Polynomial.coeff_sub] at hn
      -- Split off `r = 0` and `r = i` from `∑ r ∈ range (j + i + 1), Q.coeff r * q (j + i - r)`.
      have h0_mem : 0 ∈ Finset.range (j + i + 1) := Finset.mem_range.mpr (by omega)
      have hi_mem : i ∈ (Finset.range (j + i + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hi_mem] at hn
      have hrest : ∑ r ∈ ((Finset.range (j + i + 1)).erase 0).erase i,
          Q.coeff r * q (j + i - r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hr
        by_cases hri : r < i
        · have hsub : j + i - r = j + (i - r) := by omega
          rw [hsub, ih (i - r) (by omega) (by omega) (by omega), mul_zero]
        · have hlt : j + i - r < j := by omega
          rw [hq_lt _ hlt, mul_zero]
      rw [hrest, add_zero, Nat.sub_zero, Nat.add_sub_cancel, hQ0, hq_j] at hn
      have hz := hinter_zero i hi1 hik
      have h0 : P.coeff 0 * q (j + i) = 0 := by linear_combination hn + hz
      exact (mul_eq_zero.mp h0).resolve_left hP0
  have hq_jk : q (j + k) = E_val := by
    have hn := congrFun hq_PQ (j + k)
    simp only [cprod, polySeq, Polynomial.coeff_sub] at hn
    have h0_mem : 0 ∈ Finset.range (j + k + 1) := Finset.mem_range.mpr (by omega)
    have hk_mem : k ∈ (Finset.range (j + k + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hk_mem] at hn
    have hrest : ∑ r ∈ ((Finset.range (j + k + 1)).erase 0).erase k,
        Q.coeff r * q (j + k - r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hr
      by_cases hrk : r < k
      · have hsub : j + k - r = j + (k - r) := by omega
        rw [hsub, hq_mid (k - r) (by omega) (by omega), mul_zero]
      · have hlt : j + k - r < j := by omega
        rw [hq_lt _ hlt, mul_zero]
    rw [hrest, add_zero, Nat.sub_zero, Nat.add_sub_cancel, hQ0, hq_j] at hn
    have h0 : P.coeff 0 * q (j + k) = P.coeff 0 * E_val := by linear_combination hn + hE_eq
    exact mul_left_cancel₀ hP0 h0
  -- Master formal identity: `cprod (cprod (1 + (1/M) ϕ) (1 + M ψ)) q = 2 s (ϕ - ψ)`.
  have hf_re := diskMap_cprod_rearrange hϕ_rel
  have hg_re := diskMap_cprod_rearrange hψ_rel
  let A_ϕ : ℕ → ℂ := fun n => polySeq 1 n + (1 / M : ℂ) * ϕ n
  let A_ψ : ℕ → ℂ := fun n => polySeq 1 n + (1 / M : ℂ) * ψ n
  let B_ϕ : ℕ → ℂ := fun n => polySeq 1 n + (M : ℂ) * ϕ n
  let B_ψ : ℕ → ℂ := fun n => polySeq 1 n + (M : ℂ) * ψ n
  have hmaster : cprod (cprod A_ϕ B_ψ) q = fun n => (2 * s_y : ℂ) * (ϕ n - ψ n) := by
    have hstep1 : cprod (cprod A_ϕ B_ψ) q = cprod (cprod A_ϕ A_ψ) (fun n => f n - g n) := by
      calc cprod (cprod A_ϕ B_ψ) q
          = cprod (cprod A_ϕ (cprod A_ψ g)) q := by rw [hg_re]
        _ = cprod (cprod A_ϕ A_ψ) (cprod g q) := by rw [cprod_assoc, cprod_assoc, cprod_assoc]
        _ = cprod (cprod A_ϕ A_ψ) (fun n => f n - g n) := by rw [hq_cprod]
    rw [hstep1, cprod_sub_right]
    have ht1 : cprod (cprod A_ϕ A_ψ) f = cprod A_ψ B_ϕ := by
      rw [cprod_comm A_ϕ A_ψ, cprod_assoc, hf_re]
    have ht2 : cprod (cprod A_ϕ A_ψ) g = cprod A_ϕ B_ψ := by
      rw [cprod_assoc, hg_re]
    rw [ht1, ht2]
    ext n
    have hAB : ∀ (u v : ℕ → ℂ),
        cprod (fun i => polySeq 1 i + (1 / M : ℂ) * u i) (fun i => polySeq 1 i + (M : ℂ) * v i) n =
        polySeq 1 n + (M : ℂ) * v n + (1 / M : ℂ) * u n + cprod u v n := fun u v =>
      cprod_one_add_mul_one_add (by
        have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_val_pos.ne'
        field_simp [hMne]) u v n
    dsimp only [A_ψ, B_ϕ, A_ϕ, B_ψ]
    rw [hAB ψ ϕ, hAB ϕ ψ, cprod_comm ψ ϕ]
    have h2s : (2 * s_y : ℂ) = (M : ℂ) - (1 / M : ℂ) := by
      rw [hs_eq]; push_cast; ring
    rw [h2s]; ring
  -- Extract `ϕ n = ψ n` for `n < j`, `2 s (ϕ j - ψ j) = d_val`, and the equation at `j + k`.
  have hϕψ_lt : ∀ n < j, ϕ n = ψ n := by
    intro n hnj
    have hn := congrFun hmaster n
    have hlhs0 : cprod (cprod A_ϕ B_ψ) q n = 0 := by
      unfold cprod
      exact Finset.sum_eq_zero fun r hr => by
        rw [hq_lt (n - r) (by omega), mul_zero]
    rw [hlhs0] at hn
    have h2s_ne : (2 * s_y : ℂ) ≠ 0 := by
      rw [show (2 * s_y : ℂ) = ((2 * s_y : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_ne_zero]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hn.symm).resolve_left h2s_ne)
  -- Define `U n = (ϕ (n + j) - ψ (n + j)) / 2` and `V n = (ϕ n + ψ n) / 2`.
  let U : ℕ → ℂ := fun n => (ϕ (n + j) - ψ (n + j)) / 2
  let V : ℕ → ℂ := fun n => (ϕ n + ψ n) / 2
  have hU_sum : Summable (fun n => ‖U n‖) := by
    have h1 := ((hϕ_sum.comp_injective (add_left_injective j)).add
      (hψ_sum.comp_injective (add_left_injective j))).mul_right (1 / 2 : ℝ)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
    dsimp only [U, Function.comp_def]
    rw [norm_div, Complex.norm_ofNat]
    have := norm_sub_le (ϕ (n + j)) (ψ (n + j))
    linarith
  have hV_sum : Summable (fun n => ‖V n‖) := by
    have h1 := (hϕ_sum.add hψ_sum).mul_right (1 / 2 : ℝ)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
    dsimp only [V]
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (ϕ n) (ψ n)
    linarith
  have hV0 : V 0 = 0 := by simp [V, hϕ0, hψ0]
  -- Evaluate `U` and `V` on `‖z‖ = 1`: `‖evalSeries U z‖ ≤ 1` and `‖U(z)‖^2 + ‖V(z)‖^2 ≤ 1`.
  have hU_eval : ∀ z : ℂ, ‖z‖ = 1 →
      evalSeries U z * z ^ j = (evalSeries ϕ z - evalSeries ψ z) / 2 := by
    intro z hz
    have hdiff_sum : Summable (fun n => ((ϕ n - ψ n) / 2) * z ^ n) := by
      have h1 := (summable_term_of_norm_le_one hϕ_sum hz.le).of_norm
      have h2 := (summable_term_of_norm_le_one hψ_sum hz.le).of_norm
      have h3 := (h1.sub h2).mul_right ((2 : ℂ)⁻¹)
      refine h3.congr fun n => ?_; ring
    have hshift := (hasSum_nat_add_iff' j).mpr hdiff_sum.hasSum
    have hpre0 : ∑ i ∈ Finset.range j, ((ϕ i - ψ i) / 2) * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hϕψ_lt i (Finset.mem_range.mp hi), sub_self, zero_div, zero_mul]
    rw [hpre0, sub_zero] at hshift
    have hU_eq : (∑' n, U n * z ^ n) * z ^ j = ∑' n, ((ϕ (n + j) - ψ (n + j)) / 2) * z ^ (n + j) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n => ?_; dsimp only [U]; rw [pow_add]; ring
    rw [show evalSeries U z = ∑' n, U n * z ^ n from rfl, hU_eq, hshift.tsum_eq]
    have h1 := (summable_term_of_norm_le_one hϕ_sum hz.le).of_norm
    have h2 := (summable_term_of_norm_le_one hψ_sum hz.le).of_norm
    calc (∑' n, (ϕ n - ψ n) / 2 * z ^ n)
        = (∑' n, (ϕ n * z ^ n - ψ n * z ^ n)) / 2 := by
          rw [div_eq_mul_inv, ← tsum_mul_right]; refine tsum_congr fun n => by ring
      _ = (evalSeries ϕ z - evalSeries ψ z) / 2 := by rw [h1.tsum_sub h2]; rfl
  have hV_eval : ∀ z : ℂ, ‖z‖ = 1 →
      evalSeries V z = (evalSeries ϕ z + evalSeries ψ z) / 2 := by
    intro z hz
    have h1 := (summable_term_of_norm_le_one hϕ_sum hz.le).of_norm
    have h2 := (summable_term_of_norm_le_one hψ_sum hz.le).of_norm
    unfold evalSeries V
    calc (∑' n, (ϕ n + ψ n) / 2 * z ^ n)
        = (∑' n, (ϕ n * z ^ n + ψ n * z ^ n)) / 2 := by
          rw [div_eq_mul_inv, ← tsum_mul_right]; refine tsum_congr fun n => by ring
      _ = ((∑' n, ϕ n * z ^ n) + ∑' n, ψ n * z ^ n) / 2 := by rw [h1.tsum_add h2]
  have hUV_para : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries U z‖ ^ 2 + ‖evalSeries V z‖ ^ 2 ≤ 1 := by
    intro z hz
    have hUn : ‖evalSeries U z‖ = ‖(evalSeries ϕ z - evalSeries ψ z) / 2‖ := by
      have h1 := congrArg norm (hU_eval z hz)
      rw [norm_mul, norm_pow, hz, one_pow, mul_one] at h1
      exact h1
    rw [hUn, hV_eval z hz, norm_div, norm_div, Complex.norm_ofNat]
    set w1 := evalSeries ϕ z
    set w2 := evalSeries ψ z
    have hpar : ‖w1 - w2‖ ^ 2 + ‖w1 + w2‖ ^ 2 = 2 * (‖w1‖ ^ 2 + ‖w2‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]; ring
    have h1 : ‖w1‖ ^ 2 ≤ 1 := by nlinarith [hϕ_norm z hz, norm_nonneg w1]
    have h2 : ‖w2‖ ^ 2 ≤ 1 := by nlinarith [hψ_norm z hz, norm_nonneg w2]
    nlinarith
  have hU_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries U z‖ ≤ 1 := fun z hz => by
    have := hUV_para z hz
    nlinarith [sq_nonneg ‖evalSeries V z‖, norm_nonneg (evalSeries U z)]
  -- Parseval on `U` and `V` gives `∑' n, ‖U n‖^2 + ∑' n, ‖V n‖^2 ≤ 1`.
  have hU_sq_sum : Summable (fun n => ‖U n‖ ^ 2) := by
    have hp := Summable.mul_of_nonneg hU_sum hU_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa only [Function.comp_def, sq] using
      hp.comp_injective (i := fun n : ℕ => (n, n)) (fun _ _ h => (Prod.mk.inj h).1)
  have hV_sq_sum : Summable (fun n => ‖V n‖ ^ 2) := by
    have hp := Summable.mul_of_nonneg hV_sum hV_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa only [Function.comp_def, sq] using
      hp.comp_injective (i := fun n : ℕ => (n, n)) (fun _ _ h => (Prod.mk.inj h).1)
  have hUV_l2 : (∑' n, ‖U n‖ ^ 2) + (∑' n, ‖V n‖ ^ 2) ≤ 1 := by
    rw [parseval_absSeries hU_sum, parseval_absSeries hV_sum]
    have hcont_tc : Continuous (fun t : UnitAddCircle => (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := (1 : ℝ)))
    have hUint : Integrable (fun t : UnitAddCircle =>
        ‖evalSeries U (AddCircle.toCircle t)‖ ^ 2) volume :=
      (((continuousOn_evalSeries hU_sum).comp_continuous hcont_tc
        (fun t => by simp [Circle.norm_coe])).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hVint : Integrable (fun t : UnitAddCircle =>
        ‖evalSeries V (AddCircle.toCircle t)‖ ^ 2) volume :=
      (((continuousOn_evalSeries hV_sum).comp_continuous hcont_tc
        (fun t => by simp [Circle.norm_coe])).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hUVint : Integrable (fun t : UnitAddCircle =>
        ‖evalSeries U (AddCircle.toCircle t)‖ ^ 2 +
          ‖evalSeries V (AddCircle.toCircle t)‖ ^ 2) volume := hUint.add hVint
    rw [← MeasureTheory.integral_add hUint hVint]
    calc ∫ t : UnitAddCircle,
            (‖evalSeries U (AddCircle.toCircle t)‖ ^ 2 +
              ‖evalSeries V (AddCircle.toCircle t)‖ ^ 2)
        ≤ ∫ _ : UnitAddCircle, (1 : ℝ) :=
          MeasureTheory.integral_mono hUVint (integrable_const 1) fun t =>
            hUV_para _ (Circle.norm_coe _)
      _ = 1 := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  -- Extract `U 0 = d_val / (4 s_y)`, `a = ‖U 0‖ = p_y / s_y`, `δ = √(1 - a^2)`.
  have hU0_eq : (4 * s_y : ℂ) * U 0 = d_val := by
    have hj := congrFun hmaster j
    have hA0 : A_ϕ 0 = 1 := by simp [A_ϕ, polySeq, hϕ0]
    have hB0 : B_ψ 0 = 1 := by simp [B_ψ, polySeq, hψ0]
    have hlhs : cprod (cprod A_ϕ B_ψ) q j = q j := by
      unfold cprod
      rw [Finset.sum_eq_single 0]
      · simp [hA0, hB0]
      · intro r hr hr0
        have hlt : j - r < j := by have := Finset.mem_range.mp hr; omega
        rw [hq_lt _ hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
    rw [hlhs, hq_j] at hj
    dsimp only [U]; rw [zero_add]; linear_combination -hj
  set a_y := p_y / s_y
  have hU0_norm : ‖U 0‖ = a_y := by
    have h1 := congrArg norm hU0_eq
    rw [norm_mul, show (4 * s_y : ℂ) = ((4 * s_y : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    dsimp only [a_y, p_y]
    have h4s : 4 * s_y ≠ 0 := by linarith
    field_simp [hs_pos.ne']
    linarith
  have ha_le1 : a_y ≤ 1 := (div_le_one hs_pos).mpr hp_le_s
  have ha_nn : 0 ≤ a_y := div_nonneg hp_pos.le hs_pos.le
  set δ_y := √(1 - a_y ^ 2)
  have hδ_nn : 0 ≤ δ_y := Real.sqrt_nonneg _
  have hδ_sq : δ_y ^ 2 = 1 - a_y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hV_l2 : (∑' n, ‖V n‖ ^ 2) ≤ δ_y ^ 2 := by
    have h0_le : ‖U 0‖ ^ 2 ≤ ∑' n, ‖U n‖ ^ 2 :=
      hU_sq_sum.le_tsum 0 fun _ _ => sq_nonneg _
    rw [hU0_norm] at h0_le
    linarith
  -- Extract the key coefficient identity at `j + k`: `4 s U k = E_val + d_val * (2 c V k + cprod V V k)`.
  have hUk_eq : (4 * s_y : ℂ) * U k =
      E_val + d_val * ((2 * c_y : ℂ) * V k + cprod V V k) := by
    have hjk := congrFun hmaster (j + k)
    have hA0 : A_ϕ 0 = 1 := by simp [A_ϕ, polySeq, hϕ0]
    have hB0 : B_ψ 0 = 1 := by simp [B_ψ, polySeq, hψ0]
    have hAB0 : cprod A_ϕ B_ψ 0 = 1 := by simp [cprod, hA0, hB0]
    have hABk : cprod A_ϕ B_ψ k = (2 * c_y : ℂ) * V k + cprod V V k := by
      have hϕ_eq_V : ∀ i ≤ k, ϕ i = V i := fun i hi => by
        dsimp only [V]; rw [hϕψ_lt i (by omega)]; ring
      have hψ_eq_V : ∀ i ≤ k, ψ i = V i := fun i hi => by
        dsimp only [V]; rw [hϕψ_lt i (by omega)]; ring
      -- Expand `cprod A_ϕ B_ψ k`.
      have hexp : cprod A_ϕ B_ψ k =
          polySeq 1 k + (M : ℂ) * ψ k + (1 / M : ℂ) * ϕ k + cprod ϕ ψ k :=
        cprod_one_add_mul_one_add (by
          have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_val_pos.ne'
          field_simp [hMne]) ϕ ψ k
      rw [hexp]
      have h1k : polySeq 1 k = 0 := by simp [polySeq, Polynomial.coeff_one, show k ≠ 0 by omega]
      have hcp_VV : cprod ϕ ψ k = cprod V V k := by
        unfold cprod
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hϕ_eq_V i hi', hψ_eq_V (k - i) (by omega)]
      rw [h1k, zero_add, hϕ_eq_V k le_rfl, hψ_eq_V k le_rfl, hcp_VV]
      have h2c : (2 * c_y : ℂ) = (M : ℂ) + (1 / M : ℂ) := by
        rw [hc_eq]; push_cast; ring
      rw [h2c]; ring
    have hlhs : cprod (cprod A_ϕ B_ψ) q (j + k) =
        q (j + k) + cprod A_ϕ B_ψ k * q j := by
      set AB := cprod A_ϕ B_ψ
      unfold cprod
      have h0_mem : 0 ∈ Finset.range (j + k + 1) := Finset.mem_range.mpr (by omega)
      have hk_mem : k ∈ (Finset.range (j + k + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hk_mem]
      have hrest : ∑ r ∈ ((Finset.range (j + k + 1)).erase 0).erase k,
          AB r * q (j + k - r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hr
        by_cases hrk : r < k
        · have hsub : j + k - r = j + (k - r) := by omega
          rw [hsub, hq_mid (k - r) (by omega) (by omega), mul_zero]
        · have hlt : j + k - r < j := by omega
          rw [hq_lt _ hlt, mul_zero]
      rw [hrest, add_zero, Nat.sub_zero, Nat.add_sub_cancel, hAB0, one_mul]
    rw [hlhs, hq_jk, hq_j, hABk] at hjk
    have hrhs : (2 * s_y : ℂ) * (ϕ (j + k) - ψ (j + k)) = (4 * s_y : ℂ) * U k := by
      dsimp only [U]; rw [add_comm j k]; ring
    rw [hrhs] at hjk
    linear_combination -hjk
  -- Bounds: `‖U k‖ ≤ δ^2`, `‖2 c V k + cprod V V k‖ ≤ 2 c δ`, hence `‖E_val‖ ≤ 4 s (δ^2 + 2 c a δ)`.
  have hUk_bd : ‖U k‖ ≤ δ_y ^ 2 := by
    have h1 := wiener_coeff_bound hU_sum one_pos hU_norm hk1
    rw [div_one, hU0_norm] at h1
    linarith
  have hVV_bd : ‖cprod V V k‖ ≤ δ_y ^ 2 - ‖V k‖ ^ 2 := by
    have hsum_le : ∑ i ∈ Finset.range (k + 1), ‖V i‖ ^ 2 ≤ δ_y ^ 2 :=
      (hV_sq_sum.sum_le_tsum (Finset.range (k + 1)) (fun _ _ => sq_nonneg _)).trans hV_l2
    rw [Finset.sum_range_succ] at hsum_le
    have hcp_le : ‖cprod V V k‖ ≤ ∑ i ∈ Finset.range k, ‖V i‖ ^ 2 := by
      unfold cprod
      rw [Finset.sum_range_succ, Nat.sub_self, hV0, mul_zero, add_zero]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Finset.sum_range_succ', hV0, zero_mul, add_zero]
      calc ‖∑ i ∈ Finset.range k', V (i + 1) * V (k' + 1 - (i + 1))‖
          ≤ ∑ i ∈ Finset.range k', ‖V (i + 1) * V (k' + 1 - (i + 1))‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range k', ‖V (i + 1)‖ * ‖V (k' - i)‖ :=
            Finset.sum_congr rfl fun _ _ => by rw [norm_mul, Nat.add_sub_add_right]
        _ ≤ ∑ i ∈ Finset.range k', ((‖V (i + 1)‖ ^ 2 + ‖V (k' - i)‖ ^ 2) / 2) :=
            Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖V (i + 1)‖ - ‖V (k' - i)‖)]
        _ = (∑ i ∈ Finset.range k', ‖V (i + 1)‖ ^ 2 + ∑ i ∈ Finset.range k', ‖V (k' - i)‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = ∑ i ∈ Finset.range k', ‖V (i + 1)‖ ^ 2 := by
            have hrefl : ∑ i ∈ Finset.range k', ‖V (k' - i)‖ ^ 2 =
                ∑ i ∈ Finset.range k', ‖V (i + 1)‖ ^ 2 := by
              rw [← Finset.sum_range_reflect (fun i => ‖V (i + 1)‖ ^ 2) k']
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i < k' := Finset.mem_range.mp hi
              have hidx : k' - 1 - i + 1 = k' - i := by omega
              rw [hidx]
            linarith
        _ = ∑ i ∈ Finset.range (k' + 1), ‖V i‖ ^ 2 := by
            rw [Finset.sum_range_succ', hV0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    linarith
  have hVk_le_δ : ‖V k‖ ≤ δ_y := by
    have h1 : ‖V k‖ ^ 2 ≤ δ_y ^ 2 :=
      (hV_sq_sum.le_tsum k fun _ _ => sq_nonneg _).trans hV_l2
    nlinarith only [h1, hδ_nn, norm_nonneg (V k)]
  have hc_ge1 : 1 ≤ c_y := Real.one_le_cosh m_y
  have hV_comb : ‖(2 * c_y : ℂ) * V k + cprod V V k‖ ≤ 2 * c_y * δ_y := by
    have h1 : ‖(2 * c_y : ℂ) * V k + cprod V V k‖ ≤ 2 * c_y * ‖V k‖ + (δ_y ^ 2 - ‖V k‖ ^ 2) := by
      calc ‖(2 * c_y : ℂ) * V k + cprod V V k‖
          ≤ ‖(2 * c_y : ℂ) * V k‖ + ‖cprod V V k‖ := norm_add_le _ _
        _ = 2 * c_y * ‖V k‖ + ‖cprod V V k‖ := by
            rw [norm_mul, show (2 * c_y : ℂ) = ((2 * c_y : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ 2 * c_y * ‖V k‖ + (δ_y ^ 2 - ‖V k‖ ^ 2) := by linarith only [hVV_bd]
    have hδ_le1 : δ_y ≤ 1 := by nlinarith only [hδ_sq, hδ_nn, sq_nonneg a_y]
    have h2 : 2 * c_y * ‖V k‖ + (δ_y ^ 2 - ‖V k‖ ^ 2) ≤ 2 * c_y * δ_y := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hVk_le_δ) (show 0 ≤ 2 * c_y - δ_y - ‖V k‖ by linarith only [hc_ge1, hδ_le1, hVk_le_δ])]
    exact h1.trans h2
  have hE_step1 : ‖E_val‖ ≤ 4 * s_y * (δ_y ^ 2 + 2 * c_y * a_y * δ_y) := by
    have hE_re : E_val = (4 * s_y : ℂ) * U k - d_val * ((2 * c_y : ℂ) * V k + cprod V V k) := by
      linear_combination -hUk_eq
    rw [hE_re]
    calc ‖(4 * s_y : ℂ) * U k - d_val * ((2 * c_y : ℂ) * V k + cprod V V k)‖
        ≤ ‖(4 * s_y : ℂ) * U k‖ + ‖d_val * ((2 * c_y : ℂ) * V k + cprod V V k)‖ :=
          norm_sub_le _ _
      _ = 4 * s_y * ‖U k‖ + ‖d_val‖ * ‖(2 * c_y : ℂ) * V k + cprod V V k‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hs_pos.le]
      _ ≤ 4 * s_y * δ_y ^ 2 + (4 * s_y * a_y) * (2 * c_y * δ_y) := by
          have hd_eq_4sa : ‖d_val‖ = 4 * s_y * a_y := by
            dsimp only [a_y, p_y]; field_simp [hs_pos.ne']
          rw [hd_eq_4sa]
          have h1 : 4 * s_y * ‖U k‖ ≤ 4 * s_y * δ_y ^ 2 := by nlinarith only [hs_pos, hUk_bd]
          have h2 : 4 * s_y * a_y * ‖(2 * c_y : ℂ) * V k + cprod V V k‖ ≤
              4 * s_y * a_y * (2 * c_y * δ_y) :=
            mul_le_mul_of_nonneg_left hV_comb (by positivity)
          linarith only [h1, h2]
      _ = 4 * s_y * (δ_y ^ 2 + 2 * c_y * a_y * δ_y) := by ring
  exact inter_hyperbolic_bound hp_pos hu_nn hs_pos hc_ge1 hp_le_s ha_nn ha_le1 rfl hδ_sq
    (by dsimp only [s_y, u_y, x_y]; congr 1; ring)
    (by dsimp only [c_y, u_y, x_y]; congr 1; ring) hE_step1

/-! ### 4. Circle Integrals for `p` and `c_x` -/

/-- `∫ t : UnitAddCircle, ‖1 + toCircle t‖ / 4 = 1 / π`. -/
lemma integral_unitAddCircle_p_eq :
    (∫ t : UnitAddCircle, ‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) = 1 / π := by
  change (∫ t : AddCircle (1 : ℝ), ‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4 ∂AddCircle.haarAddCircle) = 1 / π
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ))]
  simp only [zero_add, smul_eq_mul, inv_one, one_mul]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpt : ∀ θ : ℝ, ‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)‖ / 4 =
      |Real.cos (π * θ)| / 2 := by
    intro θ
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have harg : (↑(2 * π / 1 * θ) : ℂ) * Complex.I = (2 * π * θ : ℝ) * Complex.I := by
      congr 1; exact_mod_cast (by ring : 2 * π / 1 * θ = 2 * π * θ)
    rw [harg]
    have hfac : (1 : ℂ) + Complex.exp ((2 * π * θ : ℝ) * Complex.I) =
        Complex.exp ((π * θ : ℝ) * Complex.I) * ((2 * Real.cos (π * θ) : ℝ) : ℂ) := by
      have hcosC : ((2 * Real.cos (π * θ) : ℝ) : ℂ) =
          Complex.exp (((π * θ : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((π * θ : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
          mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), neg_mul]
      rw [hcosC, mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : ((π * θ : ℝ) : ℂ) * Complex.I + ((π * θ : ℝ) : ℂ) * Complex.I =
          ((2 * π * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : ((π * θ : ℝ) : ℂ) * Complex.I + -(((π * θ : ℝ) : ℂ) * Complex.I) = 0 := by ring
      rw [h1, h2, Complex.exp_zero, add_comm]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  simp_rw [hpt]
  have hcont_abs : Continuous (fun θ : ℝ => |Real.cos (π * θ)| / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs).div_const 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable 0 (1 / 2)) (hcont_abs.intervalIntegrable (1 / 2) 1)]
  have hI1 : (∫ θ in (0 : ℝ)..(1 / 2), |Real.cos (π * θ)| / 2) = 1 / (2 * π) := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos (π * θ)| / 2)
        (fun θ : ℝ => Real.cos (π * θ) / 2) (Set.uIcc 0 (1 / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
      have hcos_nn : 0 ≤ Real.cos (π * θ) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩
      dsimp only
      rw [abs_of_nonneg hcos_nn]
    rw [intervalIntegral.integral_congr hcongr]
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ => Real.sin (π * x) / (2 * π)) (Real.cos (π * θ) / 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => π * x) π θ := by
        simpa using (hasDerivAt_id θ).const_mul π
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (π * x)) (Real.cos (π * θ) * π) θ := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (π * θ)).comp θ h1
      have h2 := hsin.div_const (2 * π)
      have hval : Real.cos (π * θ) * π / (2 * π) = Real.cos (π * θ) / 2 := by
        have hpi : π ≠ 0 := pi_ne_zero; field_simp [hpi]
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2).intervalIntegrable _ _)]
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, mul_zero, Real.sin_zero,
      zero_div, sub_zero]
  have hI2 : (∫ θ in (1 / 2 : ℝ)..1, |Real.cos (π * θ)| / 2) = 1 / (2 * π) := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos (π * θ)| / 2)
        (fun θ : ℝ => -(Real.cos (π * θ) / 2)) (Set.uIcc (1 / 2) 1) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hθ
      have hcos_np : Real.cos (π * θ) ≤ 0 := by
        have h1 : Real.cos (π * θ) = -Real.cos (π - π * θ) := by rw [Real.cos_pi_sub]; ring
        rw [h1]
        have h2 : 0 ≤ Real.cos (π - π * θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hθ.2], by nlinarith [pi_pos, hθ.1]⟩
        linarith
      dsimp only
      rw [abs_of_nonpos hcos_np]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hF : ∀ θ ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -(Real.sin (π * x) / (2 * π))) (-(Real.cos (π * θ) / 2)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => π * x) π θ := by
        simpa using (hasDerivAt_id θ).const_mul π
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (π * x)) (Real.cos (π * θ) * π) θ := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (π * θ)).comp θ h1
      have h2 := (hsin.div_const (2 * π)).neg
      have hval : -(Real.cos (π * θ) * π / (2 * π)) = -(Real.cos (π * θ) / 2) := by
        have hpi : π ≠ 0 := pi_ne_zero; field_simp [hpi]
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2).neg).intervalIntegrable _ _)]
    rw [mul_one, Real.sin_pi, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
    ring
  rw [hI1, hI2]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi]; ring

/-- `∫ t : UnitAddCircle, (‖1 + toCircle t‖ / 4) ^ 2 = 1 / 8`. -/
lemma integral_unitAddCircle_p_sq_eq :
    (∫ t : UnitAddCircle, (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) ^ 2) = 1 / 8 := by
  change (∫ t : AddCircle (1 : ℝ), (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) ^ 2 ∂AddCircle.haarAddCircle) = 1 / 8
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ))]
  simp only [zero_add, smul_eq_mul, inv_one, one_mul]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpt : ∀ θ : ℝ, (‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)‖ / 4) ^ 2 =
      (1 + Real.cos (2 * π * θ)) / 8 := by
    intro θ
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have harg : (↑(2 * π / 1 * θ) : ℂ) * Complex.I = (2 * π * θ : ℝ) * Complex.I := by
      congr 1; exact_mod_cast (by ring : 2 * π / 1 * θ = 2 * π * θ)
    rw [harg, div_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq (2 * π * θ)
    nlinarith
  simp_rw [hpt]
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x + Real.sin (2 * π * x) / (2 * π)) / 8)
        ((1 + Real.cos (2 * π * θ)) / 8) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * π)
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * π * x)) (Real.cos (2 * π * θ) * (2 * π)) θ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (2 * π * θ)).comp θ h1
    have h2 := ((hasDerivAt_id θ).add (hsin.div_const (2 * π))).div_const 8
    have hval : (1 + Real.cos (2 * π * θ) * (2 * π) / (2 * π)) / 8 =
        (1 + Real.cos (2 * π * θ)) / 8 := by
      have h2pi : 2 * π ≠ 0 := by positivity
      field_simp [h2pi]
    rwa [hval] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const 8).intervalIntegrable _ _)]
  rw [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero]; ring

/-! ### 5. Draft 27 Lemma `le:inter`: Clearing All Intermediate Coefficients -/

/-- **Draft 27 Lemma `le:inter`** (`first_limit_initial.tex`):
Under the hypotheses of `first_layer_binomial`, all intermediate quotient coefficients at
indices `j + 1, ..., 2 * j - 1` vanish identically:
for every `1 ≤ k < j`, `layer F (j + k) - layer G (j + k) - d * layer G k = 0`. -/
theorem lemma_inter {m j : ℕ} (_hj : 1 ≤ j)
    {F G : Manuscript.D23.Laurent (Manuscript.D23.Index (m + 1))}
    (_hF0 : F ≠ 0)
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1),
      ‖Manuscript.D23.torusEval F x‖ = ‖Manuscript.D23.torusEval G x‖)
    (_hlog : Manuscript.D23.logMeasure F ≤ Real.log rho)
    (hA0 : layer F 0 ≠ 0)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    {v₁ v₂ : Manuscript.D23.Index m} {s₁ s₂ : ℤ}
    (hv12 : v₁ ≠ v₂) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1)
    (hD_eq : layer F j - layer G j =
      (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer F 0)
    (hufn_int : Integrable (fun y : Torus m =>
      (fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖) -
        Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
          (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖))) volume)
    (hufn_nn : ∀ᵐ y : Torus m,
      0 ≤ (fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖) -
        Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
          (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖)))
    (hslack : Manuscript.D23.logMeasure (layer F 0) +
      (∫ y : Torus m,
        ((fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖) -
          Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
            (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖)))) < (13 : ℝ) / 1000) :
    ∀ k, 1 ≤ k → k < j →
      layer F (j + k) - layer G (j + k) -
        (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer G k = 0 := by
  set A := layer F 0
  set d_laur : Manuscript.D23.Laurent (Manuscript.D23.Index m) :=
    AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂
  have hd_ne0 : d_laur ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Manuscript.D23.Laurent (Manuscript.D23.Index m) => R.coeff v₁) h0
    change (Finsupp.single v₁ s₁ + Finsupp.single v₂ s₂ :
      Manuscript.D23.Index m →₀ ℤ) v₁ = (0 : Manuscript.D23.Index m →₀ ℤ) v₁ at hc
    rw [add_apply, Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl,
      ite_eq_right hv12, add_zero, zero_apply] at hc
    rw [hc, abs_zero] at hs₁; norm_num at hs₁
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hkj
    by_contra hRk_ne
    set Rk := layer F (j + k) - layer G (j + k) - d_laur * layer G k
    have hRk_int := (Manuscript.D23.log_integrable hRk_ne).1
    have hRk_ae := (Manuscript.D23.log_integrable hRk_ne).2
    have hA_int := (Manuscript.D23.log_integrable hA0).1
    have hA_ae := (Manuscript.D23.log_integrable hA0).2
    have hd_ae := (Manuscript.D23.log_integrable hd_ne0).2
    -- Set up `p_fn`, `cx_fn`, `u_fn` on `Torus m`.
    let p_fn : Torus m → ℝ := fun y => ‖Manuscript.D23.torusEval d_laur y‖ / 4
    let cx_fn : Torus m → ℝ := fun y => √(1 + (p_fn y) ^ 2)
    let u_fn : Torus m → ℝ := fun y =>
      (fiberLog F y - Real.log ‖Manuscript.D23.torusEval A y‖) -
        Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
          (4 * ‖Manuscript.D23.torusEval A y‖))
    set Δ := ∫ y : Torus m, u_fn y
    have hΔ_nn : 0 ≤ Δ := MeasureTheory.integral_nonneg_of_ae hufn_nn
    have hA_nn : 0 ≤ Manuscript.D23.logMeasure A := logMeasure_nonneg hA0
    have hΔ_lt : Δ < (13 : ℝ) / 1000 := by linarith
    -- Express `p_fn y = ‖1 + c0 * charF (v₂ - v₁) y‖ / 4` to evaluate `∫ p_fn` and `∫ cx_fn`.
    let c0 : ℂ := ((s₁ * s₂ : ℤ) : ℂ)
    have hs1_sq : (s₁ : ℂ) * (s₁ : ℂ) = 1 := by
      have : s₁ * s₁ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₁ with h | h <;> simp [h]
      exact_mod_cast this
    have hc0_norm : ‖c0‖ = 1 := by
      dsimp only [c0]; rw [Complex.norm_intCast]; push_cast; rw [abs_mul]
      have h1 : |(s₁ : ℝ)| = 1 := by exact_mod_cast hs₁
      have h2 : |(s₂ : ℝ)| = 1 := by exact_mod_cast hs₂
      rw [h1, h2, mul_one]
    have hp_eq_char : ∀ y : Torus m,
        p_fn y = ‖(1 : ℂ) + c0 * Manuscript.D23.charF (v₂ - v₁) y‖ / 4 := fun y => by
      dsimp only [p_fn]
      congr 1
      have hd_ev : Manuscript.D23.torusEval d_laur y =
          (s₁ : ℂ) * Manuscript.D23.charF v₁ y + (s₂ : ℂ) * Manuscript.D23.charF v₂ y := by
        dsimp only [d_laur]
        rw [← Manuscript.D23.evalHom_apply, map_add,
          Manuscript.D23.evalHom_apply, Manuscript.D23.evalHom_apply,
          torusEval_single, torusEval_single]
      have hch_mul : Manuscript.D23.charF v₁ y * Manuscript.D23.charF (v₂ - v₁) y =
          Manuscript.D23.charF v₂ y := by
        rw [← Manuscript.D23.char_add, add_comm v₁, sub_add_cancel]
      have hfac : (s₁ : ℂ) * Manuscript.D23.charF v₁ y + (s₂ : ℂ) * Manuscript.D23.charF v₂ y =
          ((s₁ : ℂ) * Manuscript.D23.charF v₁ y) *
            ((1 : ℂ) + c0 * Manuscript.D23.charF (v₂ - v₁) y) := by
        rw [mul_add, mul_one]; congr 1; dsimp only [c0]; push_cast
        calc (s₂ : ℂ) * Manuscript.D23.charF v₂ y
            = ((s₁ : ℂ) * (s₁ : ℂ)) * (s₂ : ℂ) *
                (Manuscript.D23.charF v₁ y * Manuscript.D23.charF (v₂ - v₁) y) := by
              rw [hs1_sq, one_mul, hch_mul]
          _ = (s₁ : ℂ) * Manuscript.D23.charF v₁ y *
                ((s₁ : ℂ) * (s₂ : ℂ) * Manuscript.D23.charF (v₂ - v₁) y) := by ring
      have hs1_norm : ‖(s₁ : ℂ)‖ = 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast hs₁
      rw [hd_ev, hfac, norm_mul, norm_mul, hs1_norm, Manuscript.D23.char_norm, one_mul, one_mul]
    have hp_le_half : ∀ y : Torus m, p_fn y ≤ 1 / 2 := fun y => by
      rw [hp_eq_char y]
      have h1 : ‖(1 : ℂ) + c0 * Manuscript.D23.charF (v₂ - v₁) y‖ ≤ 2 := by
        calc ‖(1 : ℂ) + c0 * Manuscript.D23.charF (v₂ - v₁) y‖
            ≤ ‖(1 : ℂ)‖ + ‖c0 * Manuscript.D23.charF (v₂ - v₁) y‖ := norm_add_le _ _
          _ = 1 + 1 := by rw [norm_one, norm_mul, hc0_norm, Manuscript.D23.char_norm, mul_one]
          _ = 2 := by norm_num
      linarith
    have hcx_le_54 : ∀ y : Torus m, cx_fn y ≤ √(5 / 4) := fun y => by
      dsimp only [cx_fn]
      apply Real.sqrt_le_sqrt
      have h1 := hp_le_half y
      have h2 : 0 ≤ p_fn y := div_nonneg (norm_nonneg _) (by norm_num)
      nlinarith
    have hcx_ge1 : ∀ y : Torus m, 1 ≤ cx_fn y := fun y => by
      dsimp only [cx_fn]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + (p_fn y) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (p_fn y)))
    have hp_cont : Continuous p_fn :=
      ((Manuscript.D23.torusEval d_laur).continuous.norm).div_const 4
    have hcx_cont : Continuous cx_fn :=
      Real.continuous_sqrt.comp (continuous_const.add (hp_cont.pow 2))
    have hp_int : Integrable p_fn volume :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp2_int : Integrable (fun y => (p_fn y) ^ 2) volume :=
      (hp_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcx_int : Integrable cx_fn volume :=
      hcx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlog_cx_int : Integrable (fun y => Real.log (cx_fn y)) volume :=
      (Continuous.log hcx_cont fun y => (by linarith [hcx_ge1 y] : cx_fn y ≠ 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hp_mean : (∫ y : Torus m, p_fn y) = 1 / π := by
      have hg_cont : Continuous (fun z : ℂ => ‖(1 : ℂ) + z‖ / 4) :=
        ((continuous_const.add continuous_id).norm).div_const 4
      have hres := integral_comp_charF_eq (g := fun z : ℂ => ‖(1 : ℂ) + z‖ / 4)
        (sub_ne_zero.mpr hv12.symm) hc0_norm hg_cont
      calc (∫ y : Torus m, p_fn y)
          = ∫ y : Torus m, ‖(1 : ℂ) + c0 * Manuscript.D23.charF (v₂ - v₁) y‖ / 4 :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hp_eq_char)
        _ = ∫ t : UnitAddCircle, ‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4 := hres
        _ = 1 / π := integral_unitAddCircle_p_eq
    have hp2_mean : (∫ y : Torus m, (p_fn y) ^ 2) = 1 / 8 := by
      have hg_cont : Continuous (fun z : ℂ => (‖(1 : ℂ) + z‖ / 4) ^ 2) :=
        (((continuous_const.add continuous_id).norm).div_const 4).pow 2
      have hres := integral_comp_charF_eq (g := fun z : ℂ => (‖(1 : ℂ) + z‖ / 4) ^ 2)
        (sub_ne_zero.mpr hv12.symm) hc0_norm hg_cont
      calc (∫ y : Torus m, (p_fn y) ^ 2)
          = ∫ y : Torus m, (‖(1 : ℂ) + c0 * Manuscript.D23.charF (v₂ - v₁) y‖ / 4) ^ 2 :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by
              dsimp only; rw [hp_eq_char y])
        _ = ∫ t : UnitAddCircle, (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) ^ 2 := hres
        _ = 1 / 8 := integral_unitAddCircle_p_sq_eq
    have hcx_mean_le : (∫ y : Torus m, cx_fn y) ≤ 17 / 16 := by
      have hpt : ∀ y : Torus m, cx_fn y ≤ 1 + (p_fn y) ^ 2 / 2 := fun y => by
        dsimp only [cx_fn]
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_nonneg ((p_fn y) ^ 2)]
      calc (∫ y : Torus m, cx_fn y)
          ≤ ∫ y : Torus m, (1 + (p_fn y) ^ 2 / 2) :=
            MeasureTheory.integral_mono hcx_int ((integrable_const _).add (hp2_int.div_const 2)) hpt
        _ = 1 + (∫ y : Torus m, (p_fn y) ^ 2) / 2 := by
            rw [MeasureTheory.integral_add (integrable_const _) (hp2_int.div_const 2),
              MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
              MeasureTheory.integral_div]
        _ = 17 / 16 := by rw [hp2_mean]; norm_num
    -- Pointwise a.e. bound from `fiber_inter_coeff_bound`.
    let H_fn : Torus m → ℝ := fun y =>
      8 * √(u_fn y) * (√(u_fn y) + √(2 * p_fn y * cx_fn y))
    let G_fn : Torus m → ℝ := fun y =>
      Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖ -
        (3 / 2) * u_fn y - Real.log (cx_fn y)
    have hG_int : Integrable G_fn volume :=
      ((hRk_int.sub hA_int).sub (hufn_int.const_mul (3 / 2))).sub hlog_cx_int
    have hpt_bound : ∀ᵐ y : Torus m, Real.exp (G_fn y) ≤ H_fn y := by
      filter_upwards [hA_ae, hRk_ae, hd_ae] with y hyA hyRk hyd
      have hA_ne : Manuscript.D23.torusEval A y ≠ 0 := norm_ne_zero_iff.mp hyA
      have hd_ne : Manuscript.D23.torusEval d_laur y ≠ 0 := norm_ne_zero_iff.mp hyd
      have hRk_pos : 0 < ‖Manuscript.D23.torusEval Rk y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyRk)
      have hA_pos : 0 < ‖Manuscript.D23.torusEval A y‖ := norm_pos_iff.mpr hA_ne
      set P := fiberPoly F y
      set Q := fiberPoly G y
      have hP0 : P.coeff 0 ≠ 0 := by rwa [fiberPoly_coeff hF_nn y 0]
      have hPQ_lt : ∀ i < j, P.coeff i = Q.coeff i := fun i hi => by
        rw [fiberPoly_coeff hF_nn y i, fiberPoly_coeff hG_nn y i, heq_lt i hi]
      have hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖ := fun z hz =>
        fiberPoly_eval_norm_eq hF_nn hG_nn hnorm_eq y hz
      have hd_poly : P.coeff j - Q.coeff j = P.coeff 0 * Manuscript.D23.torusEval d_laur y := by
        rw [fiberPoly_coeff hF_nn y j, fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
        have h1 : Manuscript.D23.torusEval (layer F j) y - Manuscript.D23.torusEval (layer G j) y =
            Manuscript.D23.torusEval (layer F j - layer G j) y := by
          rw [← Manuscript.D23.evalHom_apply, ← Manuscript.D23.evalHom_apply,
            ← Manuscript.D23.evalHom_apply, map_sub]
        rw [h1, hD_eq, ← Manuscript.D23.evalHom_apply, map_mul,
          Manuscript.D23.evalHom_apply, Manuscript.D23.evalHom_apply, mul_comm]
      have hinter_poly : ∀ i, 1 ≤ i → i < k →
          P.coeff (j + i) - Q.coeff (j + i) - Manuscript.D23.torusEval d_laur y * Q.coeff i = 0 := by
        intro i hi1 hik
        rw [fiberPoly_coeff hF_nn y (j + i), fiberPoly_coeff hG_nn y (j + i),
          fiberPoly_coeff hG_nn y i]
        have h0 := ih i hik hi1 (by omega)
        have hev := congrArg (fun R => Manuscript.D23.torusEval R y) h0
        simp only [← Manuscript.D23.evalHom_apply, map_sub, map_mul, map_zero] at hev
        simpa only [Manuscript.D23.evalHom_apply] using hev
      let E_val : ℂ := Manuscript.D23.torusEval Rk y / Manuscript.D23.torusEval A y
      have hE_poly : P.coeff (j + k) - Q.coeff (j + k) -
          Manuscript.D23.torusEval d_laur y * Q.coeff k = P.coeff 0 * E_val := by
        rw [fiberPoly_coeff hF_nn y (j + k), fiberPoly_coeff hG_nn y (j + k),
          fiberPoly_coeff hG_nn y k, fiberPoly_coeff hF_nn y 0]
        dsimp only [E_val]
        rw [mul_div_cancel₀ _ hA_ne]
        dsimp only [Rk]
        simp only [← Manuscript.D23.evalHom_apply, map_sub, map_mul]
      have hfib := fiber_inter_coeff_bound hk1 hkj hP0 hPQ_lt hPQ_norm hd_poly hd_ne
        hinter_poly hE_poly
      -- Identify `u_y = u_fn y`, `p_y = p_fn y`, `cx_y = cx_fn y`.
      have hP0_eq : ‖P.coeff 0‖ = ‖Manuscript.D23.torusEval A y‖ := by
        rw [fiberPoly_coeff hF_nn y 0]
      have hD_norm : ‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
          (4 * ‖Manuscript.D23.torusEval A y‖) = p_fn y := by
        rw [hD_eq, ← Manuscript.D23.evalHom_apply, map_mul, Manuscript.D23.evalHom_apply,
          Manuscript.D23.evalHom_apply, norm_mul]
        dsimp only [p_fn]
        field_simp [hA_pos.ne']
      have hu_eq : Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖ - Real.arsinh (p_fn y) = u_fn y := by
        dsimp only [u_fn, fiberLog]
        rw [hP0_eq, hD_norm]
      have hbd := hfib.2
      rw [hP0_eq] at hbd
      have hu_match : Real.log P.mahlerMeasure - Real.log ‖Manuscript.D23.torusEval A y‖ -
          Real.arsinh (‖Manuscript.D23.torusEval d_laur y‖ / 4) = u_fn y := by
        simpa only [p_fn, hP0_eq] using hu_eq
      rw [hu_match] at hbd
      have hE_norm : ‖E_val‖ = ‖Manuscript.D23.torusEval Rk y‖ / ‖Manuscript.D23.torusEval A y‖ :=
        norm_div _ _
      have hexp_G : Real.exp (G_fn y) =
          ‖E_val‖ / (Real.exp (3 * u_fn y / 2) * cx_fn y) := by
        dsimp only [G_fn]
        rw [Real.exp_sub, Real.exp_sub, Real.exp_sub,
          Real.exp_log hRk_pos, Real.exp_log hA_pos,
          Real.exp_log (by linarith [hcx_ge1 y]), hE_norm,
          show (3 / 2 : ℝ) * u_fn y = 3 * u_fn y / 2 by ring, div_div, div_div]
      rw [hexp_G, div_le_iff₀ (mul_pos (Real.exp_pos _) (by linarith [hcx_ge1 y]))]
      dsimp only [H_fn, p_fn, cx_fn] at hbd ⊢
      linarith
    -- Integrability of `H_fn` and `exp ∘ G_fn`, and Cauchy-Schwarz bound on `∫ H_fn`.
    have hsqrt_u_meas : AEStronglyMeasurable (fun y => √(u_fn y)) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hufn_int.aestronglyMeasurable
    have hsqrt_2pc_cont : Continuous (fun y => √(2 * p_fn y * cx_fn y)) :=
      Real.continuous_sqrt.comp ((continuous_const.mul hp_cont).mul hcx_cont)
    have h2pc_int : Integrable (fun y => 2 * p_fn y * cx_fn y) volume :=
      ((continuous_const.mul hp_cont).mul hcx_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsqrt_u2_int : Integrable (fun y => (√(u_fn y)) ^ 2) volume := by
      refine hufn_int.congr ?_
      filter_upwards [hufn_nn] with y hy
      exact (Real.sq_sqrt hy).symm
    have hsqrt_2pc2_int : Integrable (fun y => (√(2 * p_fn y * cx_fn y)) ^ 2) volume := by
      refine h2pc_int.congr ?_
      filter_upwards with y
      exact (Real.sq_sqrt (by positivity)).symm
    have hcross_int : Integrable (fun y => √(u_fn y) * √(2 * p_fn y * cx_fn y)) volume := by
      have hdom_int : Integrable (fun y => u_fn y + 2 * p_fn y * cx_fn y) volume :=
        hufn_int.add h2pc_int
      refine hdom_int.mono' (hsqrt_u_meas.mul hsqrt_2pc_cont.aestronglyMeasurable) ?_
      filter_upwards [hufn_nn] with y hy
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : √(u_fn y) * √(2 * p_fn y * cx_fn y) ≤
          ((√(u_fn y)) ^ 2 + (√(2 * p_fn y * cx_fn y)) ^ 2) / 2 := by
        nlinarith [sq_nonneg (√(u_fn y) - √(2 * p_fn y * cx_fn y))]
      rw [Real.sq_sqrt hy, Real.sq_sqrt (by positivity)] at h1
      nlinarith [show 0 ≤ 2 * p_fn y * cx_fn y by positivity]
    have hH_int : Integrable H_fn volume := by
      have hrew : H_fn = fun y => 8 * (√(u_fn y)) ^ 2 + 8 * (√(u_fn y) * √(2 * p_fn y * cx_fn y)) := by
        ext y; dsimp only [H_fn]; ring
      rw [hrew]
      exact (hsqrt_u2_int.const_mul 8).add (hcross_int.const_mul 8)
    have hexpG_int : Integrable (fun y => Real.exp (G_fn y)) volume := by
      refine hH_int.mono' (Real.continuous_exp.comp_aestronglyMeasurable hG_int.aestronglyMeasurable) ?_
      filter_upwards [hpt_bound] with y hy
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hy
    have hH_bound : (∫ y : Torus m, H_fn y) ≤ 8 * √Δ * (√(2 * √(5 / 4) / π) + √Δ) := by
      have hrew : H_fn = fun y => 8 * (√(u_fn y)) ^ 2 + 8 * (√(u_fn y) * √(2 * p_fn y * cx_fn y)) := by
        ext y; dsimp only [H_fn]; ring
      rw [hrew, MeasureTheory.integral_add (hsqrt_u2_int.const_mul 8) (hcross_int.const_mul 8),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hterm1 : (∫ y : Torus m, (√(u_fn y)) ^ 2) = Δ := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hufn_nn] with y hy
        exact Real.sq_sqrt hy
      have hterm2_cs := integral_mul_le_sqrt_mul_sqrt
        (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        hsqrt_u2_int hsqrt_2pc2_int hcross_int
      rw [hterm1] at hterm2_cs ⊢
      have h2pc_le : (∫ y : Torus m, (√(2 * p_fn y * cx_fn y)) ^ 2) ≤ 2 * √(5 / 4) / π := by
        have hcongr : (∫ y : Torus m, (√(2 * p_fn y * cx_fn y)) ^ 2) =
            ∫ y : Torus m, 2 * p_fn y * cx_fn y :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y =>
            Real.sq_sqrt (by positivity))
        rw [hcongr]
        calc (∫ y : Torus m, 2 * p_fn y * cx_fn y)
            ≤ ∫ y : Torus m, (2 * √(5 / 4)) * p_fn y :=
              MeasureTheory.integral_mono h2pc_int (hp_int.const_mul _) fun y => by
                have hp_nn : 0 ≤ p_fn y := div_nonneg (norm_nonneg _) (by norm_num)
                nlinarith [hcx_le_54 y]
          _ = 2 * √(5 / 4) * (∫ y : Torus m, p_fn y) := MeasureTheory.integral_const_mul _ _
          _ = 2 * √(5 / 4) / π := by rw [hp_mean]; ring
      have hsqrt_le : √(∫ y : Torus m, (√(2 * p_fn y * cx_fn y)) ^ 2) ≤ √(2 * √(5 / 4) / π) :=
        Real.sqrt_le_sqrt h2pc_le
      have hcs_final : ∫ y : Torus m, √(u_fn y) * √(2 * p_fn y * cx_fn y) ≤
          √Δ * √(2 * √(5 / 4) / π) :=
        hterm2_cs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
      have hΔsq : Δ = √Δ * √Δ := (Real.mul_self_sqrt hΔ_nn).symm
      nlinarith
    -- Apply Jensen to `G_fn` and `log ∘ cx_fn`, then compare with `inter_const_lt`.
    have hjensen_G : Real.exp (∫ y : Torus m, G_fn y) ≤ 8 * √Δ * (√(2 * √(5 / 4) / π) + √Δ) :=
      (exp_integral_le_integral_exp hG_int hexpG_int).trans
        ((MeasureTheory.integral_mono_ae hexpG_int hH_int hpt_bound).trans hH_bound)
    have hjensen_cx : Real.exp (∫ y : Torus m, Real.log (cx_fn y)) ≤ 17 / 16 := by
      have hexp_eq : (fun y : Torus m => Real.exp (Real.log (cx_fn y))) = cx_fn := by
        ext y; exact Real.exp_log (by linarith [hcx_ge1 y])
      have hexp_int : Integrable (fun y : Torus m => Real.exp (Real.log (cx_fn y))) volume := by
        rwa [hexp_eq]
      have h1 := exp_integral_le_integral_exp hlog_cx_int hexp_int
      rw [hexp_eq] at h1
      exact h1.trans hcx_mean_le
    -- Combine integrals: `logMeasure Rk - logMeasure A = (3/2) Δ + ∫ log cx + ∫ G`.
    have hsplit : Manuscript.D23.logMeasure Rk - Manuscript.D23.logMeasure A =
        (3 / 2) * Δ + (∫ y : Torus m, Real.log (cx_fn y)) + (∫ y : Torus m, G_fn y) := by
      have hi1 : Integrable (fun y : Torus m =>
          Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖) volume :=
        hRk_int.sub hA_int
      have hi2 : Integrable (fun y : Torus m =>
          Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖ -
            (3 / 2) * u_fn y) volume :=
        hi1.sub (hufn_int.const_mul (3 / 2))
      have hG_int_eq : (∫ y : Torus m, G_fn y) =
          Manuscript.D23.logMeasure Rk - Manuscript.D23.logMeasure A -
            (3 / 2) * Δ - ∫ y : Torus m, Real.log (cx_fn y) := by
        have h1 : (∫ y : Torus m, G_fn y) =
            (∫ y : Torus m, Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖ -
              (3 / 2) * u_fn y) - ∫ y : Torus m, Real.log (cx_fn y) :=
          MeasureTheory.integral_sub hi2 hlog_cx_int
        have h2 : (∫ y : Torus m, Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖ -
              (3 / 2) * u_fn y) =
            (∫ y : Torus m, Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖) -
              ∫ y : Torus m, (3 / 2) * u_fn y :=
          MeasureTheory.integral_sub hi1 (hufn_int.const_mul (3 / 2))
        have h3 : (∫ y : Torus m, Real.log ‖Manuscript.D23.torusEval Rk y‖ - Real.log ‖Manuscript.D23.torusEval A y‖) =
            Manuscript.D23.logMeasure Rk - Manuscript.D23.logMeasure A :=
          MeasureTheory.integral_sub hRk_int hA_int
        rw [h1, h2, h3, MeasureTheory.integral_const_mul]
      linarith
    have hRk_nn : 0 ≤ Manuscript.D23.logMeasure Rk := logMeasure_nonneg hRk_ne
    have hLHS_ge : Real.exp (-Manuscript.D23.logMeasure A) ≤
        Real.exp (Manuscript.D23.logMeasure Rk - Manuscript.D23.logMeasure A) :=
      Real.exp_le_exp.mpr (by linarith)
    have hRHS_lt : Real.exp (Manuscript.D23.logMeasure Rk - Manuscript.D23.logMeasure A) <
        Real.exp (-(13 / 1000 : ℝ)) := by
      rw [hsplit, Real.exp_add, Real.exp_add]
      have h1 : Real.exp ((3 / 2) * Δ) ≤ Real.exp (39 / 2000 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : √Δ ≤ √((13 : ℝ) / 1000) := Real.sqrt_le_sqrt hΔ_lt.le
      have h3 : 8 * √Δ * (√(2 * √(5 / 4) / π) + √Δ) ≤
          8 * √((13 : ℝ) / 1000) * (√(2 * √(5 / 4) / π) + √((13 : ℝ) / 1000)) := by
        have hnn1 : 0 ≤ √Δ := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ √(2 * √(5 / 4) / π) := Real.sqrt_nonneg _
        nlinarith
      have hprod : Real.exp ((3 / 2) * Δ) * Real.exp (∫ y : Torus m, Real.log (cx_fn y)) *
          Real.exp (∫ y : Torus m, G_fn y) ≤
          8 * √((13 : ℝ) / 1000) * Real.exp (39 / 2000) * (17 / 16) *
            (√(2 * √(5 / 4) / π) + √((13 : ℝ) / 1000)) := by
        have hp1 : Real.exp ((3 / 2) * Δ) * Real.exp (∫ y : Torus m, Real.log (cx_fn y)) ≤
            Real.exp (39 / 2000) * (17 / 16) :=
          mul_le_mul h1 hjensen_cx (Real.exp_nonneg _) (Real.exp_nonneg _)
        have hp2 := mul_le_mul hp1 (hjensen_G.trans h3) (Real.exp_nonneg _) (by positivity)
        linarith
      exact hprod.trans_lt inter_const_lt
    have hlogA_gt : (13 : ℝ) / 1000 < Manuscript.D23.logMeasure A := by
      have hlt := Real.exp_lt_exp.mp (hLHS_ge.trans_lt hRHS_lt)
      linarith
    linarith

end FirstLimit
