module

public import Boyd.Attainment.Trinomials
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open Real Complex MeasureTheory Filter Topology UnitAddTorus

namespace FirstLimit

/-!
# Reproducible Rational Bounds for Draft 27

The coefficient comparisons use the following rational estimates.
The constants below are those proved in Lean.
- `log_rho_lt` gives `log rho < 0.32309`,
- `arsinh_ge_poly4`, `arsinh_ge_poly6`, `arsinh_le_poly5`,
- `mean_arsinh_half_sin_gt` and `mean_arsinh_one_add_gt` (`> 0.31016`),
- `slack_lt_013` (`log rho - ∫ x < 0.013`),
- `three_term_roots_bound` (`> 0.325`),
- `alt2_exp_bound` and `alt2_linear_bound` (for excluding Alternative 2),
- `inter_const_lt` (`< exp(-0.013)` for Lemma `le:inter`),
- `weight_poly_lt_49`, `energy_const_lt_85`, `cosh_cube_le`, `cosine_branch_sum_gt`.
-/

/-- Helper: `Real.exp x` upper bound on `0 ≤ x ≤ 1` via 6-term Taylor bound. -/
private lemma num_exp_le_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 500 := by
  have hbd := Real.exp_bound (x := x) (n := 6) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  have hup := (abs_le.mp hbd).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add] at hup
  have hx6 : |x| ^ 6 = x ^ 6 := by rw [abs_of_nonneg hx0]
  rw [hx6] at hup
  have hrem : x ^ 6 * (7 / (720 * 6)) ≤ x ^ 6 / 500 := by
    have hnn : 0 ≤ x ^ 6 := pow_nonneg hx0 6
    nlinarith only [hnn]
  linarith only [hup, hrem]

/-- Helper: `Real.exp x` lower bound on `0 ≤ x`: `1 + x + x^2/2 + x^3/6 ≤ exp x`. -/
private lemma num_exp_ge_taylor3 {x : ℝ} (hx0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add] at h
  norm_num at h ⊢
  linarith only [h]

/-- Exact 6-periodic Fourier series for `log rho` via `log_rho_eq_integral`. -/
private lemma num_log_rho_series :
    Real.log rho = (√3 / (2 * π)) *
      ∑' m : ℕ, (1 / ((6 * m + 1 : ℝ) ^ 2) + 1 / ((6 * m + 2 : ℝ) ^ 2) -
        1 / ((6 * m + 4 : ℝ) ^ 2) - 1 / ((6 * m + 5 : ℝ) ^ 2)) := by
  -- For `r ∈ (0, 1)`, integrate `log ‖1 + r * exp(2 θ I)‖ = ∑ (-1)^k r^(k+1) cos(2(k+1)θ)/(k+1)`
  -- over `θ ∈ [0, π/3]`, then let `r → 1⁻` using uniform continuity on `[0, π/3]`.
  let F : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(π / 3),
    Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖
  let G : ℝ → ℝ := fun r => (1 / 2) * ∑' k : ℕ,
    ((-1 : ℝ) ^ k * r ^ (k + 1) * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 3))) / (((k + 1 : ℕ) : ℝ) ^ 2)
  have hnorm_ge : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (π / 3),
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (r : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖ := by
    intro r hr θ hθ
    have hre_ge : (1 / 2 : ℝ) ≤ ((1 : ℂ) + (r : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      have hcos : -(1 / 2 : ℝ) ≤ Real.cos (2 * θ) := by
        have h1 : Real.cos (2 * (π / 3)) ≤ Real.cos (2 * θ) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩
            ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
            (by linarith [hθ.2])
        have h2 : Real.cos (2 * (π / 3)) = -(1 / 2 : ℝ) := by
          rw [show (2 : ℝ) * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        linarith
      nlinarith only [hr.1, hr.2, hcos]
    exact hre_ge.trans (Complex.re_le_norm _)
  have hFG_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1, F r = G r := by
    intro r hr
    have hr_abs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
    have hterm_hasSum : ∀ θ : ℝ,
        HasSum (fun k : ℕ => (-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ))
          (Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖) := by
      intro θ
      have hz : ‖(r : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      have hlogC := Complex.hasSum_taylorSeries_log hz
      have hre := Complex.reCLM.hasSum hlogC
      simp only [Complex.reCLM_apply] at hre
      rw [Complex.log_re] at hre
      have hshift := (hasSum_nat_add_iff' 1).mpr hre
      simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, Complex.zero_re,
        sub_zero] at hshift
      refine hshift.congr_fun fun k => ?_
      rw [mul_pow, ← Complex.exp_natCast_mul]
      have hexp : ((k + 1 : ℕ) : ℂ) * (((2 * θ : ℝ) : ℂ) * Complex.I) =
          (((2 * ((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast]
      have hpow_neg1 : (-1 : ℂ) ^ (k + 1 + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [pow_succ, pow_succ, mul_assoc, show (-1 : ℂ) * -1 = 1 by norm_num, mul_one]
        push_cast; rfl
      rw [hpow_neg1]
      have hrew : ((((-1 : ℝ) ^ k : ℝ) : ℂ) * (((r ^ (k + 1) : ℝ) : ℂ) *
            Complex.exp (((2 * ((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) /
            (((k + 1 : ℕ) : ℝ) : ℂ)) =
          ((((-1 : ℝ) ^ k * r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (((2 * ((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      ring
    -- Uniformly dominated on `[0, π/3]`, swap `∫` and `∑'`.
    have hdom : Summable (fun k : ℕ => r ^ (k + 1)) :=
      (summable_geometric_of_lt_one hr.1.le hr.2).comp_injective Nat.succ_injective
    have hint_swap : ∫ θ in (0 : ℝ)..(π / 3),
        (∑' k : ℕ, (-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ)) =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(π / 3),
          (-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ) := by
      have h0le : (0 : ℝ) ≤ π / 3 := by positivity
      rw [intervalIntegral.integral_of_le h0le]
      simp_rw [intervalIntegral.integral_of_le h0le]
      symm
      refine MeasureTheory.integral_tsum_of_summable_integral_norm (fun k => ?_) ?_
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 (π / 3)).1
      · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
          (hdom.mul_left (π / 3))
        have hle_pt : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 3),
            ‖(-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ)‖ ≤
              r ^ (k + 1) := fun θ _ => by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_pow, abs_of_pos hr.1, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
          have hc1 : |Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hrnn : 0 ≤ r ^ (k + 1) := pow_nonneg hr.1.le _
          have hm : r ^ (k + 1) * |Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ)| ≤ r ^ (k + 1) :=
            mul_le_of_le_one_right hrnn hc1
          exact (div_le_self (mul_nonneg hrnn (abs_nonneg _)) hk1).trans hm
        calc ∫ θ in Set.Ioc (0 : ℝ) (π / 3),
              ‖(-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ)‖
            ≤ ∫ _ in Set.Ioc (0 : ℝ) (π / 3), r ^ (k + 1) :=
              setIntegral_mono_on (Continuous.intervalIntegrable (by fun_prop) 0 (π / 3)).1.norm
                (integrableOn_const (by simp)) measurableSet_Ioc hle_pt
          _ = (π / 3) * r ^ (k + 1) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h0le, sub_zero]
    have hF_eq : F r = ∑' k : ℕ, ∫ θ in (0 : ℝ)..(π / 3),
        (-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [F]
      rw [← hint_swap]
      exact intervalIntegral.integral_congr fun θ _ => (hterm_hasSum θ).tsum_eq.symm
    rw [hF_eq]
    dsimp only [G]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hcos_int : ∫ θ in (0 : ℝ)..(π / 3), Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 3)) / (2 * ((k + 1 : ℕ) : ℝ)) := by
      let c : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
      have hc_ne : c ≠ 0 := by positivity
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 3),
          HasDerivAt (fun x => Real.sin (c * x) / c) (Real.cos (c * θ)) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x => c * x) c θ := by
          simpa using (hasDerivAt_id' θ).const_mul c
        have h2 := (Real.hasDerivAt_sin (c * θ)).comp θ h1
        have h3 := h2.div_const c
        rwa [mul_div_cancel_right₀ _ hc_ne] at h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 (π / 3))]
      simp [c]
    have hpull : ∫ θ in (0 : ℝ)..(π / 3),
        (-1 : ℝ) ^ k * r ^ (k + 1) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ) =
        ((-1 : ℝ) ^ k * r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          ∫ θ in (0 : ℝ)..(π / 3), Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hpull, hcos_int]
    ring
  -- Let `r_n = 1 - 1 / (n + 2) → 1⁻` in `F (r_n) = G (r_n)`.
  let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hseq_in : ∀ n, seq n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    dsimp only [seq]
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith, by linarith⟩
  have hseq_lim : Tendsto seq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hcomp := h.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n => ?_
      change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
      push_cast; ring
    have h1 := h0.const_sub 1
    rwa [sub_zero] at h1
  have hF_lim : Tendsto (fun n => F (seq n)) atTop (𝓝 (F 1)) := by
    have h0le : (0 : ℝ) ≤ π / 3 := by positivity
    simp only [F, intervalIntegral.integral_of_le h0le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => Real.log 2)
      (fun n => (ContinuousOn.intervalIntegrable (by
        refine Real.continuousOn_log.comp (Continuous.continuousOn (by fun_prop)) ?_
        intro θ hθ; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hge := hnorm_ge (seq n) ⟨(hseq_in n).1.le, (hseq_in n).2.le⟩ θ
          (Set.uIcc_of_le h0le ▸ hθ)
        linarith)).1.aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hge := hnorm_ge (seq n) ⟨(hseq_in n).1.le, (hseq_in n).2.le⟩ θ ⟨hθ.1.le, hθ.2⟩
      have hle : ‖(1 : ℂ) + (seq n : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖ ≤ 2 := by
        calc ‖(1 : ℂ) + (seq n : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖
            ≤ ‖(1 : ℂ)‖ + ‖(seq n : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖ := norm_add_le _ _
          _ = 1 + seq n := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (hseq_in n).1, Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ 2 := by linarith [(hseq_in n).2]
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log ‖(1 : ℂ) + (seq n : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖ :=
          Real.log_le_log (by norm_num) hge
        have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        linarith
      · exact Real.log_le_log (by linarith) hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hpos : ‖(1 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I)‖ ≠ 0 := by
        have hge := hnorm_ge 1 ⟨by norm_num, le_rfl⟩ θ ⟨hθ.1.le, hθ.2⟩
        linarith
      have h1 : Tendsto (fun n => (1 : ℂ) + (seq n : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I))
          atTop (𝓝 ((1 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I))) :=
        (((Complex.continuous_ofReal.tendsto 1).comp hseq_lim).mul_const _).const_add 1
      exact (Real.continuousAt_log hpos).tendsto.comp h1.norm
  have hG_lim : Tendsto (fun n => G (seq n)) atTop (𝓝 (G 1)) := by
    dsimp only [G]
    refine Tendsto.const_mul (1 / 2) ?_
    have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
      have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
      simpa only [Function.comp_def, one_div] using h
    refine tendsto_tsum_of_dominated_convergence hsumm (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · have hp : Tendsto (fun n => (seq n) ^ (k + 1)) atTop (𝓝 ((1 : ℝ) ^ (k + 1))) :=
        hseq_lim.pow (k + 1)
      have h1 := ((hp.const_mul ((-1 : ℝ) ^ k)).mul_const
        (Real.sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 3)))).div_const (((k + 1 : ℕ) : ℝ) ^ 2)
      exact h1
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_of_pos (hseq_in n).1,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2)]
      have hle1 : seq n ^ (k + 1) ≤ 1 := pow_le_one₀ (hseq_in n).1.le (hseq_in n).2.le
      have hsin : |Real.sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 3))| ≤ 1 := Real.abs_sin_le_one _
      have hnum : seq n ^ (k + 1) * |Real.sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 3))| ≤ 1 :=
        (mul_le_of_le_one_right (pow_nonneg (hseq_in n).1.le _) hsin).trans hle1
      exact div_le_div_of_nonneg_right hnum (by positivity)
  have hF1_eq_G1 : F 1 = G 1 :=
    tendsto_nhds_unique hF_lim (hG_lim.congr fun n => (hFG_eq (seq n) (hseq_in n)).symm)
  -- Identify `F 1 = ∫_0^(π/3) log (2 cos θ)` and group `G 1` into 6-term blocks!
  have hF1_eq : F 1 = ∫ θ in (0 : ℝ)..(π / 3), Real.log (2 * Real.cos θ) := by
    dsimp only [F]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 3)] at hθ
    apply congrArg Real.log
    rw [Complex.ofReal_one, one_mul]
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
    have hnorm2 : ‖(1 : ℂ) + Complex.exp ((2 * θ : ℝ) * Complex.I)‖ = 2 * Real.cos θ := by
      have hsq : ‖(1 : ℂ) + Complex.exp ((2 * θ : ℝ) * Complex.I)‖ ^ 2 = (2 * Real.cos θ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
          Complex.add_im, Complex.one_im, zero_add, Complex.exp_ofReal_mul_I_im]
        have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
        have hsc : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
        nlinarith only [h2, hsc]
      nlinarith only [hsq, norm_nonneg ((1 : ℂ) + Complex.exp ((2 * θ : ℝ) * Complex.I)), hcos_nn]
    exact hnorm2
  -- Group `G 1` into blocks of 6: `∑' k, f k = ∑' m, ∑ r ∈ range 6, f (6 * m + r)`.
  let gterm : ℕ → ℝ := fun k =>
    ((-1 : ℝ) ^ k * (1 : ℝ) ^ (k + 1) * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 3))) / (((k + 1 : ℕ) : ℝ) ^ 2)
  have hgsumm : Summable gterm := by
    have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
      have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
      simpa only [Function.comp_def, one_div] using h
    refine Summable.of_norm_bounded hsumm fun k => ?_
    dsimp only [gterm]
    rw [one_pow, mul_one, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hgroup : (∑' k : ℕ, gterm k) =
      ∑' m : ℕ, ∑ r ∈ Finset.range 6, gterm (6 * m + r) := by
    let e : ℕ × Fin 6 ≃ ℕ :=
      { toFun := fun p => 6 * p.1 + p.2.1
        invFun := fun n => (n / 6, ⟨n % 6, Nat.mod_lt n (by norm_num)⟩)
        left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by ext <;> dsimp <;> omega
        right_inv := fun n => by dsimp; omega }
    have hcomp : Summable (gterm ∘ e) := hgsumm.comp_injective e.injective
    rw [← e.tsum_eq gterm]
    change (∑' p : ℕ × Fin 6, (gterm ∘ e) p) = _
    rw [hcomp.tsum_prod' (fun m => (hasSum_fintype _).summable)]
    refine tsum_congr fun m => ?_
    rw [tsum_fintype]
    change ∑ b : Fin 6, gterm (6 * m + b.1) = _
    rw [Fin.sum_univ_eq_sum_range (fun r => gterm (6 * m + r)) 6]
  have hblock_eq : ∀ m : ℕ, ∑ r ∈ Finset.range 6, gterm (6 * m + r) =
      (√3 / 2) * (1 / ((6 * m + 1 : ℝ) ^ 2) + 1 / ((6 * m + 2 : ℝ) ^ 2) -
        1 / ((6 * m + 4 : ℝ) ^ 2) - 1 / ((6 * m + 5 : ℝ) ^ 2)) := by
    intro m
    have hsin_per : ∀ a : ℝ, Real.sin (a + (m : ℝ) * (2 * (2 * π))) = Real.sin a := fun a => by
      have : (m : ℝ) * (2 * (2 * π)) = ((2 * m : ℕ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    have hval : ∀ r : ℕ, Real.sin (2 * (((6 * m + r + 1 : ℕ) : ℝ)) * (π / 3)) =
        Real.sin (2 * ((r + 1 : ℕ) : ℝ) * (π / 3)) := fun r => by
      have : 2 * (((6 * m + r + 1 : ℕ) : ℝ)) * (π / 3) =
          2 * ((r + 1 : ℕ) : ℝ) * (π / 3) + (m : ℝ) * (2 * (2 * π)) := by push_cast; ring
      rw [this, hsin_per]
    have hsin1 : Real.sin (2 * ((1 : ℕ) : ℝ) * (π / 3)) = √3 / 2 := by
      rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) * (π / 3) = π - π / 3 by push_cast; ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    have hsin2 : Real.sin (2 * ((2 : ℕ) : ℝ) * (π / 3)) = -(√3 / 2) := by
      rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) * (π / 3) = π / 3 + π by push_cast; ring,
        Real.sin_add_pi, Real.sin_pi_div_three]
    have hsin3 : Real.sin (2 * ((3 : ℕ) : ℝ) * (π / 3)) = 0 := by
      rw [show (2 : ℝ) * ((3 : ℕ) : ℝ) * (π / 3) = 2 * π by push_cast; ring, Real.sin_two_pi]
    have hsin4 : Real.sin (2 * ((4 : ℕ) : ℝ) * (π / 3)) = √3 / 2 := by
      rw [show (2 : ℝ) * ((4 : ℕ) : ℝ) * (π / 3) = (π - π / 3) + 2 * π by push_cast; ring,
        Real.sin_add_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hsin5 : Real.sin (2 * ((5 : ℕ) : ℝ) * (π / 3)) = -(√3 / 2) := by
      rw [show (2 : ℝ) * ((5 : ℕ) : ℝ) * (π / 3) = (π / 3 + π) + 2 * π by push_cast; ring,
        Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
    have hsin6 : Real.sin (2 * ((6 : ℕ) : ℝ) * (π / 3)) = 0 := by
      rw [show (2 : ℝ) * ((6 : ℕ) : ℝ) * (π / 3) = 0 + (2 : ℕ) * (2 * π) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hp_even : (-1 : ℝ) ^ (6 * m) = 1 := by
      rw [show 6 * m = 2 * (3 * m) by omega, pow_mul]; norm_num
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, gterm,
      one_pow, mul_one]
    rw [hval 0, hval 1, hval 2, hval 3, hval 4, hval 5,
      hsin1, hsin2, hsin3, hsin4, hsin5, hsin6]
    have hpow1 : (-1 : ℝ) ^ (6 * m + 1) = -1 := by rw [pow_add, hp_even]; norm_num
    have hpow2 : (-1 : ℝ) ^ (6 * m + 2) = 1 := by rw [pow_add, hp_even]; norm_num
    have hpow3 : (-1 : ℝ) ^ (6 * m + 3) = -1 := by rw [pow_add, hp_even]; norm_num
    have hpow4 : (-1 : ℝ) ^ (6 * m + 4) = 1 := by rw [pow_add, hp_even]; norm_num
    have hpow5 : (-1 : ℝ) ^ (6 * m + 5) = -1 := by rw [pow_add, hp_even]; norm_num
    rw [add_zero, hp_even, hpow1, hpow2, hpow3, hpow4, hpow5]
    push_cast
    ring
  rw [log_rho_eq_integral, ← hF1_eq, hF1_eq_G1]
  change (2 / π) * ((1 / 2) * ∑' k : ℕ, gterm k) = _
  rw [hgroup]
  simp_rw [hblock_eq]
  rw [tsum_mul_left]
  ring

/-- Upper bound `Real.log rho < 0.32309` (using 25 six-term blocks + telescoping tail). -/
theorem log_rho_lt : Real.log rho < (32309 : ℝ) / 100000 := by
  rw [num_log_rho_series]
  let b : ℕ → ℝ := fun m =>
    1 / ((6 * m + 1 : ℝ) ^ 2) + 1 / ((6 * m + 2 : ℝ) ^ 2) -
      1 / ((6 * m + 4 : ℝ) ^ 2) - 1 / ((6 * m + 5 : ℝ) ^ 2)
  let t : ℕ → ℝ := fun m =>
    (1 / ((6 * m + 1 : ℝ) ^ 2) - 1 / ((6 * (m + 1) + 1 : ℝ) ^ 2)) +
      (1 / ((6 * m + 2 : ℝ) ^ 2) - 1 / ((6 * (m + 1) + 2 : ℝ) ^ 2))
  have hb_nonneg : ∀ m, 0 ≤ b m := fun m => by
    dsimp only [b]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 1 / ((6 * m + 4 : ℝ) ^ 2) ≤ 1 / ((6 * m + 1 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])
    have h2 : 1 / ((6 * m + 5 : ℝ) ^ 2) ≤ 1 / ((6 * m + 2 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])
    linarith
  have hb_le_t : ∀ m, b m ≤ t m := fun m => by
    dsimp only [b, t]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 1 / ((6 * (m + 1) + 1 : ℝ) ^ 2) ≤ 1 / ((6 * m + 4 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])
    have h2 : 1 / ((6 * (m + 1) + 2 : ℝ) ^ 2) ≤ 1 / ((6 * m + 5 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])
    linarith
  have ht_hasSum : ∀ M : ℕ, HasSum (fun k => t (k + M))
      (1 / ((6 * M + 1 : ℝ) ^ 2) + 1 / ((6 * M + 2 : ℝ) ^ 2)) := by
    intro M
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (hb_nonneg _).trans (hb_le_t _))]
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, t (k + M) =
        (1 / ((6 * M + 1 : ℝ) ^ 2) + 1 / ((6 * M + 2 : ℝ) ^ 2)) -
          (1 / ((6 * ((N + M : ℕ) : ℝ) + 1) ^ 2) + 1 / ((6 * ((N + M : ℕ) : ℝ) + 2) ^ 2)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [t]
        push_cast
        ring
    simp_rw [hpart]
    have hlim0 : ∀ c : ℝ, Tendsto (fun N : ℕ => 1 / ((6 * ((N + M : ℕ) : ℝ) + c) ^ 2)) atTop (𝓝 0) := by
      intro c
      have h1 : Tendsto (fun N : ℕ => (6 * ((N + M : ℕ) : ℝ) + c) ^ 2) atTop atTop := by
        have hlin : Tendsto (fun N : ℕ => 6 * ((N + M : ℕ) : ℝ) + c) atTop atTop :=
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).const_mul_atTop
            (by norm_num)).atTop_add tendsto_const_nhds
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
      have hinv : Tendsto (fun N : ℕ => ((6 * ((N + M : ℕ) : ℝ) + c) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      simpa only [one_div] using hinv
    have hsub := ((hlim0 1).add (hlim0 2)).const_sub
      (1 / ((6 * M + 1 : ℝ) ^ 2) + 1 / ((6 * M + 2 : ℝ) ^ 2))
    rwa [add_zero, sub_zero] at hsub
  have hb_summ : Summable b := by
    have ht0 : Summable t := by simpa using (ht_hasSum 0).summable
    exact Summable.of_nonneg_of_le hb_nonneg hb_le_t ht0
  have hsplit := hb_summ.sum_add_tsum_nat_add 30
  have htail_le : (∑' k : ℕ, b (k + 30)) ≤
      1 / ((6 * 30 + 1 : ℝ) ^ 2) + 1 / ((6 * 30 + 2 : ℝ) ^ 2) := by
    have h30 := (ht_hasSum 30).tsum_eq
    norm_num at h30
    have hle := Summable.tsum_le_tsum (fun k => hb_le_t (k + 30))
      (hb_summ.comp_injective (add_left_injective 30)) (ht_hasSum 30).summable
    linarith only [hle, h30]
  have hsum_le : (∑' m : ℕ, b m) ≤
      (∑ m ∈ Finset.range 30, b m) + (1 / ((6 * 30 + 1 : ℝ) ^ 2) + 1 / ((6 * 30 + 2 : ℝ) ^ 2)) := by
    rw [← hsplit]
    exact add_le_add le_rfl htail_le
  have hsum_num : (∑ m ∈ Finset.range 30, b m) +
      (1 / ((6 * 30 + 1 : ℝ) ^ 2) + 1 / ((6 * 30 + 2 : ℝ) ^ 2)) < (117202 : ℝ) / 100000 := by
    dsimp only [b]
    norm_num [Finset.sum_range_succ]
  have hsum_bd : (∑' m : ℕ, b m) < (117202 : ℝ) / 100000 := hsum_le.trans_lt hsum_num
  have hsqrt3 : √3 < (1732051 : ℝ) / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : (3141592 : ℝ) / 1000000 < π := by linarith [Real.pi_gt_d6]
  have hfrac : √3 / (2 * π) < ((1732051 : ℝ) / 1000000) / (2 * (3141592 / 1000000)) := by
    have hnum : √3 * (2 * (3141592 / 1000000)) < ((1732051 : ℝ) / 1000000) * (2 * π) := by
      have hsq0 : 0 ≤ √3 := Real.sqrt_nonneg 3
      nlinarith only [hsqrt3, hpi, hsq0]
    rwa [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hprod : (√3 / (2 * π)) * (∑' m : ℕ, b m) <
      (((1732051 : ℝ) / 1000000) / (2 * (3141592 / 1000000))) * ((117202 : ℝ) / 100000) := by
    have h1 := mul_lt_mul_of_pos_left hsum_bd (by positivity : (0 : ℝ) < √3 / (2 * π))
    have h2 := mul_lt_mul_of_pos_right hfrac (by norm_num : (0 : ℝ) < (117202 : ℝ) / 100000)
    exact h1.trans h2
  have hfinal : (((1732051 : ℝ) / 1000000) / (2 * (3141592 / 1000000))) * ((117202 : ℝ) / 100000) <
      (32309 : ℝ) / 100000 := by norm_num
  exact hprod.trans hfinal

/-- Polynomial lower bound on `arsinh x` for `0 ≤ x ≤ 1 / 2` (4 terms). -/
theorem arsinh_ge_poly4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x - x ^ 3 / 6 + (3 / 40) * x ^ 5 - (5 / 112) * x ^ 7 ≤ Real.arsinh x := by
  let f : ℝ → ℝ := fun u =>
    Real.arsinh u - (u - u ^ 3 / 6 + (3 / 40) * u ^ 5 - (5 / 112) * u ^ 7)
  suffices hf : f 0 ≤ f x by
    simp only [f, Real.arsinh_zero] at hf
    linarith only [hf]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f ((√(1 + u ^ 2))⁻¹ - (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6)) u := by
    intro u _
    have h1 := Real.hasDerivAt_arsinh u
    have h2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6 + (3 / 40) * v ^ 5 - (5 / 112) * v ^ 7)
        (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6) u := by
      have hd1 := hasDerivAt_id' u
      have hd3 := (hasDerivAt_pow 3 u).div_const 6
      have hd5 := (hasDerivAt_pow 5 u).const_mul (3 / 40 : ℝ)
      have hd7 := (hasDerivAt_pow 7 u).const_mul (5 / 112 : ℝ)
      convert ((hd1.sub hd3).add hd5).sub hd7 using 1; ring
    exact h1.sub h2
  have hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) x,
      0 ≤ (√(1 + u ^ 2))⁻¹ - (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6) := by
    intro u hu
    set t := u ^ 2
    have ht0 : 0 ≤ t := sq_nonneg u
    have ht1 : t ≤ 1 / 4 := by dsimp only [t]; nlinarith only [hu.1, hu.2, hx1]
    set P4 := 1 - t / 2 + (3 / 8) * t ^ 2 - (5 / 16) * t ^ 3
    have hsq : (1 + t) * P4 ^ 2 ≤ 1 := by
      have hid : 1 - (1 + t) * P4 ^ 2 =
          t ^ 4 * ((35 / 64 - 7 / 32 * t) + t ^ 2 * (35 / 256 - 25 / 256 * t)) := by
        dsimp only [P4]; ring
      have h1 : 0 ≤ 35 / 64 - 7 / 32 * t := by linarith only [ht1]
      have h2 : 0 ≤ 35 / 256 - 25 / 256 * t := by linarith only [ht1]
      have hpos : 0 ≤ t ^ 4 * ((35 / 64 - 7 / 32 * t) + t ^ 2 * (35 / 256 - 25 / 256 * t)) :=
        mul_nonneg (pow_nonneg ht0 4) (add_nonneg h1 (mul_nonneg (sq_nonneg t) h2))
      linarith only [hid, hpos]
    have hrt : 0 < √(1 + t) := Real.sqrt_pos.mpr (by linarith only [ht0])
    have hP4_le : P4 ≤ (√(1 + t))⁻¹ := by
      rw [← one_div, le_div_iff₀ hrt]
      have hsq' : (P4 * √(1 + t)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [ht0]), mul_comm]; exact hsq
      nlinarith only [hsq', sq_nonneg (P4 * √(1 + t) - 1)]
    have : 1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 = P4 := by
      dsimp only [P4, t]; ring
    rw [this]; linarith only [hP4_le]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hderiv u (interior_subset hu)).deriv]
      exact hnonneg u (interior_subset hu))
  exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

/-- Polynomial lower bound on `arsinh x` for `0 ≤ x ≤ 7 / 10` (6 terms). -/
theorem arsinh_ge_poly6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 7 / 10) :
    x - x ^ 3 / 6 + (3 / 40) * x ^ 5 - (5 / 112) * x ^ 7 +
      (35 / 1152) * x ^ 9 - (63 / 2816) * x ^ 11 ≤ Real.arsinh x := by
  let f : ℝ → ℝ := fun u =>
    Real.arsinh u - (u - u ^ 3 / 6 + (3 / 40) * u ^ 5 - (5 / 112) * u ^ 7 +
      (35 / 1152) * u ^ 9 - (63 / 2816) * u ^ 11)
  suffices hf : f 0 ≤ f x by
    simp only [f, Real.arsinh_zero] at hf
    linarith only [hf]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f ((√(1 + u ^ 2))⁻¹ -
        (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 +
          (35 / 128) * u ^ 8 - (63 / 256) * u ^ 10)) u := by
    intro u _
    have h1 := Real.hasDerivAt_arsinh u
    have h2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6 + (3 / 40) * v ^ 5 - (5 / 112) * v ^ 7 +
        (35 / 1152) * v ^ 9 - (63 / 2816) * v ^ 11)
        (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 +
          (35 / 128) * u ^ 8 - (63 / 256) * u ^ 10) u := by
      have hd1 := hasDerivAt_id' u
      have hd3 := (hasDerivAt_pow 3 u).div_const 6
      have hd5 := (hasDerivAt_pow 5 u).const_mul (3 / 40 : ℝ)
      have hd7 := (hasDerivAt_pow 7 u).const_mul (5 / 112 : ℝ)
      have hd9 := (hasDerivAt_pow 9 u).const_mul (35 / 1152 : ℝ)
      have hd11 := (hasDerivAt_pow 11 u).const_mul (63 / 2816 : ℝ)
      convert ((((hd1.sub hd3).add hd5).sub hd7).add hd9).sub hd11 using 1; ring
    exact h1.sub h2
  have hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) x,
      0 ≤ (√(1 + u ^ 2))⁻¹ -
        (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 +
          (35 / 128) * u ^ 8 - (63 / 256) * u ^ 10) := by
    intro u hu
    set t := u ^ 2
    have ht0 : 0 ≤ t := sq_nonneg u
    have ht1 : t ≤ 1 / 2 := by dsimp only [t]; nlinarith only [hu.1, hu.2, hx1]
    set P6 := 1 - t / 2 + (3 / 8) * t ^ 2 - (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4 - (63 / 256) * t ^ 5
    have hsq : (1 + t) * P6 ^ 2 ≤ 1 := by
      have hid : 1 - (1 + t) * P6 ^ 2 =
          t ^ 6 * ((231 / 512 - 99 / 512 * t) +
            t ^ 2 * (2079 / 16384 - 385 / 4096 * t) +
            t ^ 4 * (4851 / 65536 - 3969 / 65536 * t)) := by
        dsimp only [P6]; ring
      have h1 : 0 ≤ 231 / 512 - 99 / 512 * t := by linarith only [ht1]
      have h2 : 0 ≤ 2079 / 16384 - 385 / 4096 * t := by linarith only [ht1]
      have h3 : 0 ≤ 4851 / 65536 - 3969 / 65536 * t := by linarith only [ht1]
      have hpos : 0 ≤ t ^ 6 * ((231 / 512 - 99 / 512 * t) +
          t ^ 2 * (2079 / 16384 - 385 / 4096 * t) +
          t ^ 4 * (4851 / 65536 - 3969 / 65536 * t)) :=
        mul_nonneg (pow_nonneg ht0 6)
          (add_nonneg (add_nonneg h1 (mul_nonneg (sq_nonneg t) h2))
            (mul_nonneg (pow_nonneg ht0 4) h3))
      linarith only [hid, hpos]
    have hrt : 0 < √(1 + t) := Real.sqrt_pos.mpr (by linarith only [ht0])
    have hP6_le : P6 ≤ (√(1 + t))⁻¹ := by
      rw [← one_div, le_div_iff₀ hrt]
      have hsq' : (P6 * √(1 + t)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [ht0]), mul_comm]; exact hsq
      nlinarith only [hsq', sq_nonneg (P6 * √(1 + t) - 1)]
    have : 1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 +
        (35 / 128) * u ^ 8 - (63 / 256) * u ^ 10 = P6 := by
      dsimp only [P6, t]; ring
    rw [this]; linarith only [hP6_le]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hderiv u (interior_subset hu)).deriv]
      exact hnonneg u (interior_subset hu))
  exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

/-- Polynomial upper bound on `arsinh x` for `0 ≤ x ≤ 7 / 10` (5 terms). -/
theorem arsinh_le_poly5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 7 / 10) :
    Real.arsinh x ≤ x - x ^ 3 / 6 + (3 / 40) * x ^ 5 - (5 / 112) * x ^ 7 +
      (35 / 1152) * x ^ 9 := by
  let f : ℝ → ℝ := fun u =>
    (u - u ^ 3 / 6 + (3 / 40) * u ^ 5 - (5 / 112) * u ^ 7 + (35 / 1152) * u ^ 9) - Real.arsinh u
  suffices hf : f 0 ≤ f x by
    simp only [f, Real.arsinh_zero] at hf
    linarith only [hf]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f ((1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 +
        (35 / 128) * u ^ 8) - (√(1 + u ^ 2))⁻¹) u := by
    intro u _
    have h1 := Real.hasDerivAt_arsinh u
    have h2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6 + (3 / 40) * v ^ 5 - (5 / 112) * v ^ 7 +
        (35 / 1152) * v ^ 9)
        (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 + (35 / 128) * u ^ 8) u := by
      have hd1 := hasDerivAt_id' u
      have hd3 := (hasDerivAt_pow 3 u).div_const 6
      have hd5 := (hasDerivAt_pow 5 u).const_mul (3 / 40 : ℝ)
      have hd7 := (hasDerivAt_pow 7 u).const_mul (5 / 112 : ℝ)
      have hd9 := (hasDerivAt_pow 9 u).const_mul (35 / 1152 : ℝ)
      convert (((hd1.sub hd3).add hd5).sub hd7).add hd9 using 1; ring
    exact h2.sub h1
  have hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) x,
      0 ≤ (1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 + (35 / 128) * u ^ 8) -
        (√(1 + u ^ 2))⁻¹ := by
    intro u hu
    set t := u ^ 2
    have ht0 : 0 ≤ t := sq_nonneg u
    have ht1 : t ≤ 1 / 2 := by dsimp only [t]; nlinarith only [hu.1, hu.2, hx1]
    set P5 := 1 - t / 2 + (3 / 8) * t ^ 2 - (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4
    have hP5_nn : 0 ≤ P5 := by
      have : P5 = (1 - t / 2) + t ^ 2 * (3 / 8 - 5 / 16 * t) + 35 / 128 * t ^ 4 := by
        dsimp only [P5]; ring
      rw [this]
      have h1 : 0 ≤ 1 - t / 2 := by linarith only [ht1]
      have h2 : 0 ≤ 3 / 8 - 5 / 16 * t := by linarith only [ht1]
      positivity
    have hsq : 1 ≤ (1 + t) * P5 ^ 2 := by
      have hid : (1 + t) * P5 ^ 2 - 1 =
          t ^ 5 * ((63 / 128 - 105 / 512 * t) +
            t ^ 2 * (135 / 1024 - 1575 / 16384 * t) +
            1225 / 16384 * t ^ 4) := by
        dsimp only [P5]; ring
      have h1 : 0 ≤ 63 / 128 - 105 / 512 * t := by linarith only [ht1]
      have h2 : 0 ≤ 135 / 1024 - 1575 / 16384 * t := by linarith only [ht1]
      have hpos : 0 ≤ t ^ 5 * ((63 / 128 - 105 / 512 * t) +
          t ^ 2 * (135 / 1024 - 1575 / 16384 * t) + 1225 / 16384 * t ^ 4) :=
        mul_nonneg (pow_nonneg ht0 5)
          (add_nonneg (add_nonneg h1 (mul_nonneg (sq_nonneg t) h2)) (by positivity))
      linarith only [hid, hpos]
    have hrt : 0 < √(1 + t) := Real.sqrt_pos.mpr (by linarith only [ht0])
    have hP5_ge : (√(1 + t))⁻¹ ≤ P5 := by
      rw [inv_le_iff_one_le_mul₀' hrt]
      have hsq' : 1 ≤ (√(1 + t) * P5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [ht0])]; exact hsq
      nlinarith only [hsq', mul_nonneg hrt.le hP5_nn]
    have : 1 - u ^ 2 / 2 + (3 / 8) * u ^ 4 - (5 / 16) * u ^ 6 + (35 / 128) * u ^ 8 = P5 := by
      dsimp only [P5, t]; ring
    rw [this]; linarith only [hP5_ge]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hderiv u (interior_subset hu)).deriv]
      exact hnonneg u (interior_subset hu))
  exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

/-- Exact odd-sine integrals on `[0, π / 2]`. -/
private lemma num_int_sin_odd :
    (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ) = 1 ∧
    (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 3) = 2 / 3 ∧
    (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 5) = 8 / 15 ∧
    (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 7) = 16 / 35 := by
  have h1 : (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ) = 1 := by
    rw [integral_sin, Real.cos_zero, Real.cos_pi_div_two]; ring
  have hrec : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (n + 2) =
      ((n + 1 : ℝ) / (n + 2 : ℝ)) * ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ n := by
    intro n
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
        HasDerivAt (fun x => -Real.cos x * Real.sin x ^ (n + 1))
          (((n + 2 : ℝ) * Real.sin θ ^ (n + 2)) - ((n + 1 : ℝ) * Real.sin θ ^ n)) θ := by
      intro θ _
      have hc := (Real.hasDerivAt_cos θ).neg
      have hs := (Real.hasDerivAt_sin θ).pow (n + 1)
      have hp := hc.mul hs
      convert hp using 1
      have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      push_cast
      have hp1 : Real.sin θ ^ (n + 1) * Real.sin θ = Real.sin θ ^ (n + 2) := by ring
      calc ((n : ℝ) + 2) * Real.sin θ ^ (n + 2) - ((n : ℝ) + 1) * Real.sin θ ^ n
          = Real.sin θ * Real.sin θ ^ (n + 1) -
              ((n : ℝ) + 1) * (1 - Real.sin θ ^ 2) * Real.sin θ ^ n := by ring
        _ = Real.sin θ * Real.sin θ ^ (n + 1) -
              ((n : ℝ) + 1) * Real.cos θ ^ 2 * Real.sin θ ^ n := by rw [hsc]
        _ = - -Real.sin θ * Real.sin θ ^ (n + 1) +
              -Real.cos θ * (((n : ℝ) + 1) * Real.sin θ ^ n * Real.cos θ) := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero n), neg_zero,
      zero_mul, mul_zero, sub_self] at hftc
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]
    linarith only [hftc]
  have h3 : (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 3) = 2 / 3 := by
    have h := hrec 1
    simp only [pow_one] at h
    rw [h1] at h
    linarith [h]
  have h5 : (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 5) = 8 / 15 := by
    have h := hrec 3
    rw [h3] at h
    linarith [h]
  have h7 : (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ 7) = 16 / 35 := by
    have h := hrec 5
    rw [h5] at h
    linarith [h]
  exact ⟨h1, h3, h5, h7⟩

/-- Lower bound on the binomial average `∫ x > 0.31016`. -/
theorem mean_arsinh_half_sin_gt :
    (31016 : ℝ) / 100000 < (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), Real.arsinh (Real.sin θ / 2) := by
  have h0le : (0 : ℝ) ≤ π / 2 := by positivity
  have hmono : (∫ θ in (0 : ℝ)..(π / 2),
      (Real.sin θ / 2 - (Real.sin θ / 2) ^ 3 / 6 + (3 / 40) * (Real.sin θ / 2) ^ 5 -
        (5 / 112) * (Real.sin θ / 2) ^ 7)) ≤
      ∫ θ in (0 : ℝ)..(π / 2), Real.arsinh (Real.sin θ / 2) := by
    refine intervalIntegral.integral_mono_on h0le
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (Real.continuous_arsinh.comp (by fun_prop)) 0 (π / 2)) fun θ hθ => ?_
    have hs0 : 0 ≤ Real.sin θ / 2 := by
      have := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [pi_pos])⟩
      linarith
    have hs1 : Real.sin θ / 2 ≤ 1 / 2 := by linarith [Real.sin_le_one θ]
    exact arsinh_ge_poly4 hs0 hs1
  obtain ⟨h1, h3, h5, h7⟩ := num_int_sin_odd
  have heval : (∫ θ in (0 : ℝ)..(π / 2),
      (Real.sin θ / 2 - (Real.sin θ / 2) ^ 3 / 6 + (3 / 40) * (Real.sin θ / 2) ^ 5 -
        (5 / 112) * (Real.sin θ / 2) ^ 7)) =
      (1 / 2) * 1 - (1 / 48) * (2 / 3) + (3 / 1280) * (8 / 15) - (5 / 14336) * (16 / 35) := by
    have hsplit : (fun θ : ℝ => Real.sin θ / 2 - (Real.sin θ / 2) ^ 3 / 6 +
        (3 / 40) * (Real.sin θ / 2) ^ 5 - (5 / 112) * (Real.sin θ / 2) ^ 7) =
        fun θ => ((1 / 2 : ℝ) * Real.sin θ - (1 / 48 : ℝ) * Real.sin θ ^ 3 +
          (3 / 1280 : ℝ) * Real.sin θ ^ 5) - (5 / 14336 : ℝ) * Real.sin θ ^ 7 := by
      funext θ; ring
    rw [hsplit]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h1, h3, h5, h7]
  rw [heval] at hmono
  have hpi : π < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / π)
  have hlow : (31016 : ℝ) / 100000 <
      (2 / π) * ((1 / 2) * 1 - (1 / 48) * (2 / 3) + (3 / 1280) * (8 / 15) - (5 / 14336) * (16 / 35)) := by
    have hnum : (31016 : ℝ) / 100000 * π <
        2 * ((1 / 2) * 1 - (1 / 48) * (2 / 3) + (3 / 1280) * (8 / 15) - (5 / 14336) * (16 / 35)) := by
      nlinarith only [hpi]
    have hdiv : (2 / π) * ((1 / 2) * 1 - (1 / 48) * (2 / 3) + (3 / 1280) * (8 / 15) -
        (5 / 14336) * (16 / 35)) =
        (2 * ((1 / 2) * 1 - (1 / 48) * (2 / 3) + (3 / 1280) * (8 / 15) -
          (5 / 14336) * (16 / 35))) / π := by ring
    rw [hdiv, lt_div_iff₀ pi_pos]
    exact hnum
  exact hlow.trans_le hmul

/-- Circle-average form of `mean_arsinh_half_sin_gt`:
`0.31016 < ∫ t : UnitAddCircle, Real.arsinh (‖1 + toCircle t‖ / 4)`. -/
theorem mean_arsinh_one_add_gt :
    (31016 : ℝ) / 100000 <
      ∫ t : UnitAddCircle, Real.arsinh (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) := by
  have heq : (∫ t : UnitAddCircle, Real.arsinh (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4)) =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), Real.arsinh (Real.sin θ / 2) := by
    change (∫ t : AddCircle (1 : ℝ),
        Real.arsinh (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) ∂AddCircle.haarAddCircle) = _
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ))]
    simp only [zero_add, smul_eq_mul, inv_one, one_mul]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    -- `‖1 + exp(2πi x)‖ = 2 * |cos(π x)| = 2 * sin(π * (1/2 - x))` on `[0, 1/2]`, symmetric on `[1/2, 1]`.
    have hnorm : ∀ x : ℝ, ‖(1 : ℂ) + (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ)‖ / 4 =
        |Real.cos (π * x)| / 2 := fun x => by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      have harg : (↑(2 * π / (1 : ℝ) * x) : ℂ) * Complex.I = ((2 * (π * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h1 : ‖(1 : ℂ) + Complex.exp ((2 * (π * x) : ℝ) * Complex.I)‖ = 2 * |Real.cos (π * x)| := by
        have hsq : ‖(1 : ℂ) + Complex.exp ((2 * (π * x) : ℝ) * Complex.I)‖ ^ 2 =
            (2 * |Real.cos (π * x)|) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
            Complex.add_im, Complex.one_im, zero_add, Complex.exp_ofReal_mul_I_im]
          have h2 : Real.cos (2 * (π * x)) = 2 * Real.cos (π * x) ^ 2 - 1 := Real.cos_two_mul (π * x)
          have hsc : Real.cos (2 * (π * x)) ^ 2 + Real.sin (2 * (π * x)) ^ 2 = 1 :=
            Real.cos_sq_add_sin_sq _
          rw [mul_pow, sq_abs]
          nlinarith only [h2, hsc]
        nlinarith only [hsq, norm_nonneg ((1 : ℂ) + Complex.exp ((2 * (π * x) : ℝ) * Complex.I)),
          abs_nonneg (Real.cos (π * x))]
      rw [harg, h1]; ring
    simp_rw [hnorm]
    have hcont : Continuous (fun x : ℝ => Real.arsinh (|Real.cos (π * x)| / 2)) :=
      Real.continuous_arsinh.comp (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := (1 / 2 : ℝ))
      (hcont.intervalIntegrable 0 (1 / 2))
      (hcont.intervalIntegrable (1 / 2) 1)]
    have hsym : (∫ x in (1 / 2 : ℝ)..(1 : ℝ), Real.arsinh (|Real.cos (π * x)| / 2)) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Real.arsinh (|Real.cos (π * x)| / 2) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x => Real.arsinh (|Real.cos (π * x)| / 2)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      norm_num at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show π * (1 - x) = π - π * x by ring, Real.cos_pi_sub, abs_neg]
    rw [hsym, ← two_mul]
    have hch : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Real.arsinh (|Real.cos (π * x)| / 2)) =
        (1 / π) * ∫ θ in (0 : ℝ)..(π / 2), Real.arsinh (Real.sin θ / 2) := by
      have h1 : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Real.arsinh (|Real.cos (π * x)| / 2)) =
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Real.arsinh (Real.sin (π / 2 - π * x) / 2) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
        rw [Real.sin_pi_div_two_sub,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hx.1, pi_pos], by nlinarith [hx.2, pi_pos]⟩)]
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u => Real.arsinh (Real.sin (π / 2 - u) / 2)) (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) pi_ne_zero
      simp only [mul_zero, smul_eq_mul, show π * (1 / 2) = π / 2 by ring] at hcomp
      rw [hcomp]
      have hflip := intervalIntegral.integral_comp_sub_left
        (fun θ => Real.arsinh (Real.sin θ / 2)) (π / 2) (a := (0 : ℝ)) (b := π / 2)
      simp only [sub_self, sub_zero] at hflip
      rw [hflip, one_div]
    rw [hch]; ring
  rw [heq]
  exact mean_arsinh_half_sin_gt

/-- Slack bound `eq:slack`: `log rho - ∫ arsinh(|1 + X|/4) < 0.013`. -/
theorem slack_lt_013 :
    Real.log rho -
      (∫ t : UnitAddCircle, Real.arsinh (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4)) <
      (13 : ℝ) / 1000 := by
  linarith [log_rho_lt, mean_arsinh_one_add_gt]

/-- Three-term averaged lower bound (`first_limit_end.tex`, Section 7(2)): `> 0.325`. -/
theorem three_term_roots_bound {l₁ l₂ l₃ n₁ n₂ : ℝ}
    (hl₁ : (30797 : ℝ) / 100000 ≤ l₁) (hl₂ : (64310 : ℝ) / 100000 ≤ l₂)
    (hl₃ : (504891 : ℝ) / 100000 ≤ l₃)
    (_hn₁ : 0 ≤ n₁) (hn₁' : n₁ ≤ (38197 : ℝ) / 100000)
    (_hn₂ : 0 ≤ n₂) (hn₂' : n₂ ≤ (261804 : ℝ) / 100000) :
    (325 : ℝ) / 1000 <
      Real.arsinh (√l₁ / 4) + Real.arsinh (√l₂ / 4) + Real.arsinh (√l₃ / 4) -
        Real.arsinh (√n₁ / 4) - Real.arsinh (√n₂ / 4) := by
  have hl₁_rt : (13873 : ℝ) / 100000 ≤ √l₁ / 4 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : (13873 * 4 / 100000 : ℝ) ≤ √l₁ := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    linarith
  have hl₂_rt : (20048 : ℝ) / 100000 ≤ √l₂ / 4 := by
    have : (20048 * 4 / 100000 : ℝ) ≤ √l₂ := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    linarith
  have hl₃_rt : (56174 : ℝ) / 100000 ≤ √l₃ / 4 := by
    have : (56174 * 4 / 100000 : ℝ) ≤ √l₃ := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    linarith
  have hn₁_rt : √n₁ / 4 ≤ (15451 : ℝ) / 100000 := by
    have : √n₁ ≤ (15451 * 4 / 100000 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
    linarith
  have hn₂_rt : √n₂ / 4 ≤ (40451 : ℝ) / 100000 := by
    have : √n₂ ≤ (40451 * 4 / 100000 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
    linarith
  have ha1 := (arsinh_ge_poly6 (x := 13873 / 100000) (by norm_num) (by norm_num)).trans
    (Real.arsinh_strictMono.monotone hl₁_rt)
  have ha2 := (arsinh_ge_poly6 (x := 20048 / 100000) (by norm_num) (by norm_num)).trans
    (Real.arsinh_strictMono.monotone hl₂_rt)
  have ha3 := (arsinh_ge_poly6 (x := 56174 / 100000) (by norm_num) (by norm_num)).trans
    (Real.arsinh_strictMono.monotone hl₃_rt)
  have hb1 := (Real.arsinh_strictMono.monotone hn₁_rt).trans
    (arsinh_le_poly5 (x := 15451 / 100000) (by norm_num) (by norm_num))
  have hb2 := (Real.arsinh_strictMono.monotone hn₂_rt).trans
    (arsinh_le_poly5 (x := 40451 / 100000) (by norm_num) (by norm_num))
  norm_num at ha1 ha2 ha3 hb1 hb2
  linarith only [ha1, ha2, ha3, hb1, hb2]

/-- Alternative 2 numerical bounds (`First_Limit.tex`, lines 112 and 127). -/
theorem alt2_exp_bound :
    Real.exp (4 * Real.log rho) - Real.exp (2 * Real.log rho) < (449 : ℝ) / 258 := by
  have h1 : Real.log rho < (32309 : ℝ) / 100000 := log_rho_lt
  have h0 : 0 ≤ Real.log rho := by
    rw [log_rho_eq_integral]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ hθ => ?_)
    refine Real.log_nonneg ?_
    have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have h1 : Real.cos (π / 3) ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hθ.1, hθ.2.trans (by linarith [pi_pos])⟩
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hθ.2
      rw [Real.cos_pi_div_three] at h1; exact h1
    linarith
  have he2_hi : Real.exp (2 * Real.log rho) < (19083 : ℝ) / 10000 := by
    have hmon := Real.exp_lt_exp.mpr (show 2 * Real.log rho < 64618 / 100000 by linarith)
    have htb := num_exp_le_taylor6 (x := 64618 / 100000) (by norm_num) (by norm_num)
    norm_num at htb
    linarith only [hmon, htb]
  have hsq : Real.exp (4 * Real.log rho) = Real.exp (2 * Real.log rho) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hsq]
  have he2_ge1 : 1 ≤ Real.exp (2 * Real.log rho) := Real.one_le_exp (by linarith)
  have hmono : Real.exp (2 * Real.log rho) ^ 2 - Real.exp (2 * Real.log rho) <
      ((19083 : ℝ) / 10000) ^ 2 - (19083 : ℝ) / 10000 := by
    nlinarith only [he2_ge1, he2_hi]
  have hnum : ((19083 : ℝ) / 10000) ^ 2 - (19083 : ℝ) / 10000 < (449 : ℝ) / 258 := by norm_num
  exact hmono.trans hnum

theorem alt2_linear_bound :
    4 * Real.exp (2 * Real.log rho) * (Real.log rho - 277 / 1000) < 1 := by
  have h1 : Real.log rho < (32309 : ℝ) / 100000 := log_rho_lt
  have he2_hi : Real.exp (2 * Real.log rho) < (191 : ℝ) / 100 := by
    have hmon := Real.exp_lt_exp.mpr (show 2 * Real.log rho < 64618 / 100000 by linarith)
    have htb := num_exp_le_taylor6 (x := 64618 / 100000) (by norm_num) (by norm_num)
    norm_num at htb
    linarith only [hmon, htb]
  have hpos := Real.exp_pos (2 * Real.log rho)
  nlinarith only [h1, he2_hi, hpos]

/-- Numerical constant for Lemma `le:inter` (`first_limit_initial.tex`, line 124). -/
theorem inter_const_lt :
    8 * √((13 : ℝ) / 1000) * Real.exp (39 / 2000) * (17 / 16) *
      (√(2 * √(5 / 4) / π) + √((13 : ℝ) / 1000)) < Real.exp (-(13 / 1000)) := by
  have hsqrt13 : √((13 : ℝ) / 1000) < 1141 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp1 : Real.exp ((39 : ℝ) / 2000) < 102 / 100 := by
    have htb := num_exp_le_taylor6 (x := 39 / 2000) (by norm_num) (by norm_num)
    norm_num at htb; linarith only [htb]
  have hsqrt54 : √((5 : ℝ) / 4) < 112 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : (314 : ℝ) / 100 < π := by linarith [Real.pi_gt_d2]
  have hinner : √(2 * √(5 / 4) / π) < 845 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ pi_pos]
    nlinarith only [hsqrt54, hpi]
  have hrhs : (987 : ℝ) / 1000 < Real.exp (-(13 / 1000)) := by
    have hinv : Real.exp (13 / 1000 : ℝ) < 1000 / 987 := by
      have htb := num_exp_le_taylor6 (x := 13 / 1000) (by norm_num) (by norm_num)
      norm_num at htb; linarith only [htb]
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    have hpos : (0 : ℝ) < 987 / 1000 := by norm_num
    have := mul_lt_mul_of_pos_left hinv hpos
    norm_num at this
    linarith only [this]
  have hlhs_lt : 8 * √((13 : ℝ) / 1000) * Real.exp (39 / 2000) * (17 / 16) *
      (√(2 * √(5 / 4) / π) + √((13 : ℝ) / 1000)) < (987 : ℝ) / 1000 := by
    have hnn1 : 0 ≤ √((13 : ℝ) / 1000) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ √(2 * √(5 / 4) / π) := Real.sqrt_nonneg _
    have hnn3 : 0 < Real.exp (39 / 2000) := Real.exp_pos _
    have hA : 8 * √((13 : ℝ) / 1000) * Real.exp (39 / 2000) * (17 / 16) <
        8 * (1141 / 10000) * (102 / 100) * (17 / 16) := by
      have h1 : 8 * √((13 : ℝ) / 1000) * Real.exp (39 / 2000) <
          8 * (1141 / 10000) * (102 / 100) := by
        have ha : 8 * √((13 : ℝ) / 1000) < 8 * (1141 / 10000) := by linarith only [hsqrt13]
        nlinarith only [ha, hexp1, hnn1, hnn3]
      linarith only [h1]
    have hB : √(2 * √(5 / 4) / π) + √((13 : ℝ) / 1000) < 845 / 1000 + 1141 / 10000 := by
      linarith only [hinner, hsqrt13]
    have hAnn : 0 ≤ 8 * √((13 : ℝ) / 1000) * Real.exp (39 / 2000) * (17 / 16) := by positivity
    have hBnn : 0 ≤ √(2 * √(5 / 4) / π) + √((13 : ℝ) / 1000) := by positivity
    nlinarith only [hA, hB, hAnn, hBnn]
  exact hlhs_lt.trans hrhs

/-- Convexity bound `(√(1 + p^2))^3 ≤ 1 + 8/5 * p^2` for `0 ≤ p ≤ 1 / 2`. -/
theorem cosh_cube_le {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (√(1 + p ^ 2)) ^ 3 ≤ 1 + (8 / 5 : ℝ) * p ^ 2 := by
  have h1 : 0 ≤ 1 + p ^ 2 := by positivity
  have hsq : ((√(1 + p ^ 2)) ^ 3) ^ 2 ≤ (1 + (8 / 5 : ℝ) * p ^ 2) ^ 2 := by
    have hlhs : ((√(1 + p ^ 2)) ^ 3) ^ 2 = (1 + p ^ 2) ^ 3 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt h1]
    rw [hlhs]
    have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith only [_hp0, hp1]
    have hdiff : (1 + (8 / 5 : ℝ) * p ^ 2) ^ 2 - (1 + p ^ 2) ^ 3 =
        p ^ 2 * ((1 / 5 : ℝ) - p ^ 2 * (11 / 25 + p ^ 2)) := by ring
    have hpos : 0 ≤ p ^ 2 * ((1 / 5 : ℝ) - p ^ 2 * (11 / 25 + p ^ 2)) := by
      have : p ^ 2 * (11 / 25 + p ^ 2) ≤ (1 / 4) * (11 / 25 + 1 / 4) := by
        nlinarith only [hp2, sq_nonneg p]
      nlinarith only [this, sq_nonneg p]
    linarith only [hdiff, hpos]
  nlinarith only [hsq, pow_nonneg (Real.sqrt_nonneg (1 + p ^ 2)) 3, sq_nonneg p]

/-- Weight majorant bound (`first_limit_second.tex`, eq:weight): `< 0.49` on `[0, 1 / 2]`,
certified by positive Bernstein expansions on `[0, 2/5]`, `[2/5, 9/20]`, `[9/20, 1/2]`. -/
theorem weight_poly_lt_49 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (p * (1 + (8 / 5 : ℝ) * p ^ 2) + 1 / 54) * (36 / 25 - (16 / 5 : ℝ) * p ^ 2) < 49 / 100 := by
  set t := 2 * p
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  suffices hpos : 0 < (49 / 100 : ℝ) -
      (p * (1 + (8 / 5 : ℝ) * p ^ 2) + 1 / 54) * (36 / 25 - (16 / 5 : ℝ) * p ^ 2) by
    linarith only [hpos]
  by_cases h1 : t ≤ 4 / 5
  · set u := (5 / 4 : ℝ) * t
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hid : (49 / 100 : ℝ) -
        (p * (1 + (8 / 5 : ℝ) * p ^ 2) + 1 / 54) * (36 / 25 - (16 / 5 : ℝ) * p ^ 2) =
        (139 / 300) * (1 - u) ^ 5 + 5 * (2611 / 7500) * u * (1 - u) ^ 4 +
        10 * (15787 / 67500) * u ^ 2 * (1 - u) ^ 3 +
        10 * (355253 / 2812500) * u ^ 3 * (1 - u) ^ 2 +
        5 * (87637 / 2812500) * u ^ 4 * (1 - u) + (55583 / 8437500) * u ^ 5 := by
      dsimp only [u, t]; ring
    rw [hid]
    have hsum1 : (1 - u) ^ 5 + u ^ 5 > 0 := by
      rcases lt_or_ge u (1 / 2) with h | h
      · have : 0 < (1 - u) ^ 5 := pow_pos (by linarith) 5
        linarith [pow_nonneg hu0 5]
      · have : 0 < u ^ 5 := pow_pos (by linarith) 5
        linarith [pow_nonneg hu1 5]
    have hmid : 0 ≤ 5 * (2611 / 7500 : ℝ) * u * (1 - u) ^ 4 +
        10 * (15787 / 67500) * u ^ 2 * (1 - u) ^ 3 +
        10 * (355253 / 2812500) * u ^ 3 * (1 - u) ^ 2 +
        5 * (87637 / 2812500) * u ^ 4 * (1 - u) := by positivity
    nlinarith only [hsum1, hmid, pow_nonneg hu0 5, pow_nonneg hu1 5]
  · push Not at h1
    by_cases h2 : t ≤ 9 / 10
    · set u := 10 * (t - 4 / 5)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
      have hid : (49 / 100 : ℝ) -
          (p * (1 + (8 / 5 : ℝ) * p ^ 2) + 1 / 54) * (36 / 25 - (16 / 5 : ℝ) * p ^ 2) =
          (55583 / 8437500) * (1 - u) ^ 5 + 5 * (9889 / 2812500) * u * (1 - u) ^ 4 +
          10 * (1088 / 703125) * u ^ 2 * (1 - u) ^ 3 +
          10 * (13417 / 16875000) * u ^ 3 * (1 - u) ^ 2 +
          5 * (433 / 312500) * u ^ 4 * (1 - u) + (6487 / 1875000) * u ^ 5 := by
        dsimp only [u, t]; ring
      rw [hid]
      have hsum1 : (1 - u) ^ 5 + u ^ 5 > 0 := by
        rcases lt_or_ge u (1 / 2) with h | h
        · have : 0 < (1 - u) ^ 5 := pow_pos (by linarith) 5
          linarith [pow_nonneg hu0 5]
        · have : 0 < u ^ 5 := pow_pos (by linarith) 5
          linarith [pow_nonneg hu1 5]
      have hmid : 0 ≤ 5 * (9889 / 2812500 : ℝ) * u * (1 - u) ^ 4 +
          10 * (1088 / 703125) * u ^ 2 * (1 - u) ^ 3 +
          10 * (13417 / 16875000) * u ^ 3 * (1 - u) ^ 2 +
          5 * (433 / 312500) * u ^ 4 * (1 - u) := by positivity
      nlinarith only [hsum1, hmid, pow_nonneg hu0 5, pow_nonneg hu1 5]
    · push Not at h2
      set u := 10 * (t - 9 / 10)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
      have hid : (49 / 100 : ℝ) -
          (p * (1 + (8 / 5 : ℝ) * p ^ 2) + 1 / 54) * (36 / 25 - (16 / 5 : ℝ) * p ^ 2) =
          (6487 / 1875000) * (1 - u) ^ 5 + 5 * (1297 / 234375) * u * (1 - u) ^ 4 +
          10 * (153421 / 16875000) * u ^ 2 * (1 - u) ^ 3 +
          10 * (8029 / 562500) * u ^ 3 * (1 - u) ^ 2 +
          5 * (2389 / 112500) * u ^ 4 * (1 - u) + (407 / 13500) * u ^ 5 := by
        dsimp only [u, t]; ring
      rw [hid]
      have hsum1 : (1 - u) ^ 5 + u ^ 5 > 0 := by
        rcases lt_or_ge u (1 / 2) with h | h
        · have : 0 < (1 - u) ^ 5 := pow_pos (by linarith) 5
          linarith [pow_nonneg hu0 5]
        · have : 0 < u ^ 5 := pow_pos (by linarith) 5
          linarith [pow_nonneg hu1 5]
      have hmid : 0 ≤ 5 * (1297 / 234375 : ℝ) * u * (1 - u) ^ 4 +
          10 * (153421 / 16875000) * u ^ 2 * (1 - u) ^ 3 +
          10 * (8029 / 562500) * u ^ 3 * (1 - u) ^ 2 +
          5 * (2389 / 112500) * u ^ 4 * (1 - u) := by positivity
      nlinarith only [hsum1, hmid, pow_nonneg hu0 5, pow_nonneg hu1 5]

/-- Energy constant bound (`first_limit_second.tex`, eq:energy): `e^0.039 * 128 * 0.013 * 0.49 < 0.85`. -/
theorem energy_const_lt_85 :
    Real.exp (39 / 1000 : ℝ) * 128 * (13 / 1000) * (49 / 100) < 85 / 100 := by
  have htb := num_exp_le_taylor6 (x := 39 / 1000) (by norm_num) (by norm_num)
  norm_num at htb
  linarith only [htb]

/-- Cosine-branch 12-term lower Riemann sum (`first_limit_second.tex`, line 101): `> 0.0138 > 0.013`. -/
theorem cosine_branch_sum_gt :
    (138 : ℝ) / 10000 <
      (7 / (11 * 24 : ℝ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) 12,
          ((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
            (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
              3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) := by
  norm_num [Finset.sum_Icc_succ_top]

end FirstLimit
