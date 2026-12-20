module

public import Boyd.LowerBound.DiscreteTests

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open Real Complex MeasureTheory Filter Topology UnitAddTorus Polynomial Manuscript.D23 Manuscript.D26

namespace FirstLimit

/-!
# Sharp Comparison and Draft 27 Multivariate Lower Bound (`first_limit_end.tex` Section 6)

Proves:
1. `model_quadratic_identities`: for unit-modulus `α, γ : ℂ` with `α ≠ γ`, the quadratic model
   `W₁(z) = 1 + α z + α γ z²` has `m₀ = log M(W₁) > 0`, `δ₀ = √(1 - p² / sinh² m₀) ≤ 1 / 2`,
   and `‖(γ² - α²) / 2‖ = 8 * cosh m₀ * p * δ₀` (where `p = ‖α - γ‖ / 4`).
2. `integral_model_logMeasure_eq_log_rho`: integrating `log M(1 + α(y) z + α(y) γ(y) z²)`
   over `y : Torus m` equals `Real.log rho`.
3. **`multivariate_lower_bound`** (Draft 27 Theorem `th:min` inequality):
   for any nonzero `P : Laurent (Index s)` coprime to `invert P` with `2 ≤ newtonDim P`,
   `Real.log rho ≤ logMeasure P`.
-/

/-- Exact algebraic identities for the quadratic model `W₁(z) = 1 + α z + α γ z²`
with `‖α‖ = ‖γ‖ = 1` and `α ≠ γ` (`first_limit_end.tex` lines 13–17). -/
lemma model_quadratic_identities {α γ : ℂ} (hα : ‖α‖ = 1) (hγ : ‖γ‖ = 1) (hne : α ≠ γ) :
    let W₁ : ℂ[X] := 1 + C α * X + C (α * γ) * X ^ 2
    let m₀ : ℝ := Real.log W₁.mahlerMeasure
    let s₀ : ℝ := Real.sinh m₀
    let c₀ : ℝ := Real.cosh m₀
    let p : ℝ := ‖α - γ‖ / 4
    let a₀ : ℝ := p / s₀
    let δ₀ : ℝ := √(1 - a₀ ^ 2)
    0 < p ∧ 0 < s₀ ∧ p = s₀ * a₀ ∧ 0 ≤ c₀ ∧ c₀ ^ 2 = 1 + s₀ ^ 2 ∧
    δ₀ ^ 2 = 1 - a₀ ^ 2 ∧ δ₀ ≤ 1 / 2 ∧
    ‖(γ ^ 2 - α ^ 2) / 2‖ = 8 * c₀ * p * δ₀ := by
  intro W₁ m₀ s₀ c₀ p a₀ δ₀
  have hα_ne : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hα; norm_num at hα
  have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, norm_zero] at hγ; norm_num at hγ
  have hαγ_ne : α * γ ≠ 0 := mul_ne_zero hα_ne hγ_ne
  have hαγ_norm : ‖α * γ‖ = 1 := by rw [norm_mul, hα, hγ, mul_one]
  have hp_pos : 0 < p := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  -- Factor `W₁` into linear factors over `ℂ`: `W₁ = C (α * γ) * (X - C z₁) * (X - C z₂)`.
  have hdeg : W₁.natDegree = 2 := by
    have h1 : (1 + C α * X : ℂ[X]).natDegree < (C (α * γ) * X ^ 2 : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 (α * γ) hαγ_ne]
      have hle : (1 + C α * X : ℂ[X]).natDegree ≤ 1 := by
        have hcx : (C α * X : ℂ[X]).natDegree ≤ 1 := by
          calc (C α * X : ℂ[X]).natDegree
              ≤ (C α : ℂ[X]).natDegree + (X : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
            _ = 1 := by simp
        calc (1 + C α * X : ℂ[X]).natDegree
            ≤ max (1 : ℂ[X]).natDegree (C α * X : ℂ[X]).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp [hcx]
      omega
    exact (Polynomial.natDegree_add_eq_right_of_natDegree_lt h1).trans
      (Polynomial.natDegree_C_mul_X_pow 2 (α * γ) hαγ_ne)
  have hdeg_ne : W₁.degree ≠ 0 := by
    intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root W₁ hdeg_ne
  obtain ⟨Q₁, hW₁_fac1⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hW₁_fac1
    have hc0 := congrArg (fun P : ℂ[X] => P.coeff 0) hW₁_fac1
    simp [W₁] at hc0
  have hQ₁_deg : Q₁.natDegree = 1 := by
    have hnd : W₁.natDegree = (X - C r₁).natDegree + Q₁.natDegree := by
      rw [hW₁_fac1, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) hQ₁_ne]
    rw [hdeg, Polynomial.natDegree_X_sub_C] at hnd; omega
  have hQ₁_deg_ne : Q₁.degree ≠ 0 := by
    intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_root Q₁ hQ₁_deg_ne
  obtain ⟨Q₂, hQ₁_fac2⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ₁_fac2; exact hQ₁_ne hQ₁_fac2
  have hQ₂_deg : Q₂.natDegree = 0 := by
    have hnd : Q₁.natDegree = (X - C r₂).natDegree + Q₂.natDegree := by
      rw [hQ₁_fac2, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₂) hQ₂_ne]
    rw [hQ₁_deg, Polynomial.natDegree_X_sub_C] at hnd; omega
  have hQ₂_eq : Q₂ = C (α * γ) := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hQ₂_deg
    have hW₁_all : W₁ = C (Q₂.coeff 0) * ((X - C r₁) * (X - C r₂)) := by
      rw [hW₁_fac1, hQ₁_fac2]; nth_rw 1 [hC]; ring
    have hc2 := congrArg (fun P : ℂ[X] => P.coeff 2) hW₁_all
    have hlhs : W₁.coeff 2 = α * γ := by
      dsimp only [W₁]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      simp
    have hrhs : (C (Q₂.coeff 0) * ((X - C r₁) * (X - C r₂))).coeff 2 = Q₂.coeff 0 := by
      rw [show (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) by
        simp only [map_add, map_mul]; ring]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hlhs, hrhs] at hc2
    rw [hC, hc2]
  have hW₁_split : W₁ = C (α * γ) * (X - C r₁) * (X - C r₂) := by
    rw [hW₁_fac1, hQ₁_fac2, hQ₂_eq]; ring
  -- Vieta identities for `r₁, r₂`.
  have hW₁_exp : W₁ = C (α * γ * (r₁ * r₂)) + C (-(α * γ * (r₁ + r₂))) * X + C (α * γ) * X ^ 2 := by
    rw [hW₁_split]; simp only [map_mul, map_add, map_neg]; ring
  have hvieta_prod : α * γ * (r₁ * r₂) = 1 := by
    have h0 := congrArg (fun P : ℂ[X] => P.coeff 0) hW₁_exp
    have hl : W₁.coeff 0 = 1 := by
      dsimp only [W₁]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp
    have hr : (C (α * γ * (r₁ * r₂)) + C (-(α * γ * (r₁ + r₂))) * X + C (α * γ) * X ^ 2).coeff 0 =
        α * γ * (r₁ * r₂) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp
    rw [hl, hr] at h0; exact h0.symm
  have hvieta_sum : -(α * γ * (r₁ + r₂)) = α := by
    have h1 := congrArg (fun P : ℂ[X] => P.coeff 1) hW₁_exp
    have hl : W₁.coeff 1 = α := by
      dsimp only [W₁]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp
    have hr : (C (α * γ * (r₁ * r₂)) + C (-(α * γ * (r₁ + r₂))) * X + C (α * γ) * X ^ 2).coeff 1 =
        -(α * γ * (r₁ + r₂)) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp
    rw [hl, hr] at h1; exact h1.symm
  have hr12_norm : ‖r₁‖ * ‖r₂‖ = 1 := by
    have h1 := congrArg norm hvieta_prod
    rw [norm_mul, hαγ_norm, one_mul, norm_mul, norm_one] at h1
    exact h1
  -- Neither root lies on the unit circle!
  have hno_unit_root : ∀ z : ℂ, W₁.eval z = 0 → ‖z‖ ≠ 1 := by
    intro z hz hzn
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
    have hconj_unit : ∀ w : ℂ, ‖w‖ = 1 → starRingEnd ℂ w = w⁻¹ := fun w hw => by
      have hwne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
      have hm : w * starRingEnd ℂ w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
      exact mul_left_cancel₀ hwne (hm.trans (mul_inv_cancel₀ hwne).symm)
    have hz_eq : 1 + α * z + α * γ * z ^ 2 = 0 := by
      simpa [W₁] using hz
    have hconj := congrArg (starRingEnd ℂ) hz_eq
    simp only [map_add, map_mul, map_pow, map_one, map_zero,
      hconj_unit α hα, hconj_unit γ hγ, hconj_unit z hzn] at hconj
    have hW2 : α * γ * z ^ 2 + γ * z + 1 = 0 := by
      have hm := congrArg (fun w => (α * γ * z ^ 2) * w) hconj
      simp only [mul_zero] at hm
      have hsimp : α * γ * z ^ 2 * (1 + α⁻¹ * z⁻¹ + α⁻¹ * γ⁻¹ * (z⁻¹) ^ 2) =
          α * γ * z ^ 2 + γ * z + 1 := by
        field_simp [hα_ne, hγ_ne, hz_ne]
      rwa [hsimp] at hm
    have hdiff : (α - γ) * z = 0 := by linear_combination hz_eq - hW2
    exact sub_ne_zero.mpr hne ((mul_eq_zero.mp hdiff).resolve_right hz_ne)
  -- Order the two roots `(z₁, z₂)` so `‖z₁‖ < 1 < ‖z₂‖`!
  have hex_ordered : ∃ z₁ z₂ : ℂ,
      W₁ = C (α * γ) * (X - C z₁) * (X - C z₂) ∧
      α * γ * (z₁ * z₂) = 1 ∧
      -(α * γ * (z₁ + z₂)) = α ∧
      ‖z₁‖ < 1 ∧ 1 < ‖z₂‖ := by
    have hr1_ne1 : ‖r₁‖ ≠ 1 := hno_unit_root r₁ hr₁
    rcases lt_or_gt_of_ne hr1_ne1 with hlt | hgt
    · have hr2_gt : 1 < ‖r₂‖ := by nlinarith [norm_nonneg r₁, norm_nonneg r₂]
      exact ⟨r₁, r₂, hW₁_split, hvieta_prod, hvieta_sum, hlt, hr2_gt⟩
    · have hr2_lt : ‖r₂‖ < 1 := by nlinarith [norm_nonneg r₁, norm_nonneg r₂]
      refine ⟨r₂, r₁, ?_, ?_, ?_, hr2_lt, hgt⟩
      · rw [hW₁_split]; ring
      · rw [mul_comm r₂ r₁]; exact hvieta_prod
      · rw [add_comm r₂ r₁]; exact hvieta_sum
  obtain ⟨z₁, z₂, hW₁_ord, hvp, hvs, hz1_lt, hz2_gt⟩ := hex_ordered
  have hz1_ne : z₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul, mul_zero] at hvp; exact zero_ne_one hvp
  have hz2_ne : z₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hvp; exact zero_ne_one hvp
  have hz12_norm : ‖z₁‖ * ‖z₂‖ = 1 := by
    have h1 := congrArg norm hvp
    rw [norm_mul, hαγ_norm, one_mul, norm_mul, norm_one] at h1; exact h1
  -- Compute `W₁.mahlerMeasure = ‖z₂‖`, hence `exp m₀ = ‖z₂‖` and `exp (-m₀) = ‖z₁‖`.
  have hM_eq : W₁.mahlerMeasure = ‖z₂‖ := by
    have hC_m : (C (α * γ) : ℂ[X]).mahlerMeasure = 1 := by
      rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Polynomial.leadingCoeff_C,
        Polynomial.roots_C, Multiset.map_zero, Multiset.prod_zero, mul_one, hαγ_norm]
    rw [hW₁_ord, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_mul,
      hC_m, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C, one_mul,
      max_eq_left hz1_lt.le, max_eq_right hz2_gt.le, one_mul]
  have hexp_m0 : Real.exp m₀ = ‖z₂‖ := by
    dsimp only [m₀]; rw [hM_eq, Real.exp_log (by linarith)]
  have hexp_neg_m0 : Real.exp (-m₀) = ‖z₁‖ := by
    rw [Real.exp_neg, hexp_m0]
    exact mul_left_cancel₀ (show ‖z₂‖ ≠ 0 by linarith)
      (by rw [mul_inv_cancel₀ (by linarith)]; linarith)
  have hm0_pos : 0 < m₀ := by
    dsimp only [m₀]; rw [hM_eq]; exact Real.log_pos hz2_gt
  have hs0_pos : 0 < s₀ := Real.sinh_pos_iff.mpr hm0_pos
  have hc0_nn : 0 ≤ c₀ := (Real.cosh_pos m₀).le
  have hc0_ge1 : 1 ≤ c₀ := Real.one_le_cosh m₀
  have hc0_sq : c₀ ^ 2 = 1 + s₀ ^ 2 := by
    dsimp only [c₀, s₀]; linarith [Real.cosh_sq_sub_sinh_sq m₀]
  -- Key identity: `α / γ = 2 + ω + ω⁻¹` where `ω = z₁ / z₂` has `‖ω‖ = exp (-2 m₀)`.
  set ω : ℂ := z₁ / z₂
  have hω_ne : ω ≠ 0 := div_ne_zero hz1_ne hz2_ne
  have hα_div_γ : α / γ = 2 + ω + ω⁻¹ := by
    have hsum_eq : z₁ + z₂ = -γ⁻¹ := by
      have h1 : α * (γ * (z₁ + z₂)) = α * (-1) := by linear_combination -hvs
      have h2 : γ * (z₁ + z₂) = -1 := mul_left_cancel₀ hα_ne h1
      field_simp [hγ_ne]; linear_combination h2
    have hγinv : γ⁻¹ = -(z₁ + z₂) := by linear_combination hsum_eq
    have hα_eq : α = -(z₁⁻¹ + z₂⁻¹) := by
      have h1 : α = (z₁ * z₂)⁻¹ * γ⁻¹ := by field_simp [hα_ne, hγ_ne, hz1_ne, hz2_ne]; linear_combination hvp
      rw [h1, hγinv]
      field_simp [hz1_ne, hz2_ne]; ring
    have hdiv : α / γ = (z₁ + z₂) * (z₁⁻¹ + z₂⁻¹) := by
      rw [hα_eq, div_eq_mul_inv, hγinv]; ring
    rw [hdiv]
    dsimp only [ω]
    field_simp [hz1_ne, hz2_ne]; ring
  set e2 : ℝ := Real.exp (2 * m₀)
  set em2 : ℝ := Real.exp (-2 * m₀)
  have he2_pos : 0 < e2 := Real.exp_pos _
  have hem2_pos : 0 < em2 := Real.exp_pos _
  have he2_mul : e2 * em2 = 1 := by
    dsimp only [e2, em2]; rw [← Real.exp_add]; simp
  have hω_norm : ‖ω‖ = em2 := by
    dsimp only [ω, em2]
    rw [norm_div, ← hexp_m0, ← hexp_neg_m0, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  -- Write `ω = em2 * u` with `‖u‖ = 1`!
  let u : ℂ := ω / (em2 : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, hω_norm, Complex.norm_real, Real.norm_of_nonneg hem2_pos.le, div_self hem2_pos.ne']
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have hω_eq : ω = (em2 : ℂ) * u := by
    dsimp only [u]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hem2_pos.ne')]
  have hω_inv_eq : ω⁻¹ = (e2 : ℂ) * starRingEnd ℂ u := by
    have hu_inv : u⁻¹ = starRingEnd ℂ u := by
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      have hm : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]
      exact mul_left_cancel₀ hu_ne ((mul_inv_cancel₀ hu_ne).trans hm.symm)
    rw [hω_eq, mul_inv, hu_inv, ← Complex.ofReal_inv]
    congr 1; exact_mod_cast (by
      apply mul_left_cancel₀ hem2_pos.ne'
      rw [mul_inv_cancel₀ hem2_pos.ne']; linarith : em2⁻¹ = e2)
  set c₂ : ℝ := Real.cosh (2 * m₀)
  set s₂ : ℝ := Real.sinh (2 * m₀)
  have hc2_eq : c₂ = (e2 + em2) / 2 := by dsimp only [c₂, e2, em2]; rw [Real.cosh_eq, neg_mul]
  have hs2_eq : s₂ = (e2 - em2) / 2 := by dsimp only [s₂, e2, em2]; rw [Real.sinh_eq, neg_mul]
  have hc2_sq : c₂ ^ 2 - s₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * m₀)
  have hre_div : (α / γ).re = 2 + 2 * c₂ * u.re := by
    rw [hα_div_γ, hω_inv_eq, hω_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.conj_re, Complex.re_ofNat]
    rw [hc2_eq]; ring
  have him_div : (α / γ).im = -2 * s₂ * u.im := by
    rw [hα_div_γ, hω_inv_eq, hω_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.conj_im, Complex.im_ofNat]
    rw [hs2_eq]; ring
  -- `‖α / γ‖^2 = 1` gives `4 * (u.re + c₂)^2 = 1`, hence `u.re = 1 / 2 - c₂`!
  have hnorm_div_sq : ((α / γ).re) ^ 2 + ((α / γ).im) ^ 2 = 1 := by
    have h1 : ‖α / γ‖ ^ 2 = 1 := by rw [norm_div, hα, hγ, div_one, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have hure_sq : 4 * (u.re + c₂) ^ 2 = 1 := by
    rw [hre_div, him_div] at hnorm_div_sq
    nlinarith only [hnorm_div_sq, hc2_sq, hu_sq]
  have hure_ge : 0 ≤ u.re + c₂ := by
    have h1 : -1 ≤ u.re := by nlinarith [hu_sq]
    have h2 : 1 ≤ c₂ := Real.one_le_cosh (2 * m₀)
    linarith
  have hure_eq : u.re = 1 / 2 - c₂ := by nlinarith only [hure_sq, hure_ge]
  have hre_val : (α / γ).re = 2 + c₂ - 2 * c₂ ^ 2 := by rw [hre_div, hure_eq]; ring
  have hc2_s0 : c₂ = 1 + 2 * s₀ ^ 2 := by
    dsimp only [c₂, s₀]; rw [Real.cosh_two_mul, Real.cosh_sq']
    ring
  have hc2_c0 : 1 + c₂ = 2 * c₀ ^ 2 := by
    dsimp only [c₂, c₀]; rw [Real.cosh_two_mul]; linarith only [Real.cosh_sq_sub_sinh_sq m₀]
  -- Compute `‖α - γ‖^2 = 16 * p^2` and `‖α + γ‖^2 = 16 * c₀^2 * (1 - a₀^2)`!
  have hsub_sq : ‖α - γ‖ ^ 2 = 2 - 2 * (α / γ).re := by
    have h1 : ‖α - γ‖ ^ 2 = ‖α / γ - 1‖ ^ 2 := by
      have : α - γ = γ * (α / γ - 1) := by field_simp [hγ_ne]
      rw [this, norm_mul, hγ, one_mul]
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith only [hnorm_div_sq]
  have hadd_sq : ‖α + γ‖ ^ 2 = 2 + 2 * (α / γ).re := by
    have h1 : ‖α + γ‖ ^ 2 = ‖α / γ + 1‖ ^ 2 := by
      have : α + γ = γ * (α / γ + 1) := by field_simp [hγ_ne]
      rw [this, norm_mul, hγ, one_mul]
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith only [hnorm_div_sq]
  have hp_sq_eq : 16 * p ^ 2 = 4 * s₀ ^ 2 * (4 * s₀ ^ 2 + 3) := by
    have hp16 : 16 * p ^ 2 = ‖α - γ‖ ^ 2 := by dsimp only [p]; ring
    rw [hp16, hsub_sq, hre_val, hc2_s0]; ring
  have ha0_sq : 1 - a₀ ^ 2 = (1 - 4 * s₀ ^ 2) / 4 := by
    have hs2_ne : s₀ ^ 2 ≠ 0 := (sq_pos_of_pos hs0_pos).ne'
    dsimp only [a₀]; rw [div_pow]
    field_simp [hs2_ne]
    nlinarith only [hp_sq_eq]
  have hadd_sq_eq : ‖α + γ‖ ^ 2 = 16 * c₀ ^ 2 * (1 - a₀ ^ 2) := by
    rw [hadd_sq, hre_val, ha0_sq]
    have h1 : 2 + 2 * (2 + c₂ - 2 * c₂ ^ 2) = 2 * (1 + c₂) * (3 - 2 * c₂) := by ring
    rw [h1, hc2_c0, hc2_s0]; ring
  have h1_sub_a0_nn : 0 ≤ 1 - a₀ ^ 2 := by
    have h1 : 0 ≤ ‖α + γ‖ ^ 2 := sq_nonneg _
    have h2 : 0 < 16 * c₀ ^ 2 := by positivity
    nlinarith only [hadd_sq_eq, h1, h2]
  have hδ0_sq : δ₀ ^ 2 = 1 - a₀ ^ 2 := Real.sq_sqrt h1_sub_a0_nn
  have hδ0_eq : ‖α + γ‖ = 4 * c₀ * δ₀ := by
    have hsq : ‖α + γ‖ ^ 2 = (4 * c₀ * δ₀) ^ 2 := by
      rw [hadd_sq_eq, mul_pow, mul_pow, hδ0_sq]; ring
    have hn1 : 0 ≤ ‖α + γ‖ := norm_nonneg _
    have hn3 : 0 ≤ 4 * c₀ * δ₀ := by positivity
    nlinarith only [hsq, hn1, hn3]
  have hδ0_le : δ₀ ≤ 1 / 2 := by
    have hle2 : ‖α + γ‖ ≤ 2 := by
      calc ‖α + γ‖ ≤ ‖α‖ + ‖γ‖ := norm_add_le α γ
        _ = 2 := by rw [hα, hγ]; norm_num
    have hn2 : 0 ≤ δ₀ := Real.sqrt_nonneg _
    nlinarith only [hδ0_eq, hle2, hc0_ge1, hn2]
  have hB_eq : ‖(γ ^ 2 - α ^ 2) / 2‖ = 8 * c₀ * p * δ₀ := by
    have hfac : (γ ^ 2 - α ^ 2) / 2 = -((α - γ) * (α + γ)) / 2 := by ring
    rw [hfac, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, hδ0_eq]
    dsimp only [p]; ring
  exact ⟨hp_pos, hs0_pos, by dsimp only [a₀]; field_simp [hs0_pos.ne'],
    hc0_nn, hc0_sq, hδ0_sq, hδ0_le, hB_eq⟩

private lemma circleAverage_eq_integral_unitAddCircle (f : ℂ → ℝ) :
    circleAverage f 0 1 = ∫ t : UnitAddCircle, f (AddCircle.toCircle t : ℂ) := by
  rw [circleAverage_def, smul_eq_mul]
  let g (θ : ℝ) : ℝ := f (circleMap 0 1 θ)
  have hsub := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1)
    (c := 2 * π) (by positivity)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ = _
  rw [← hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcircle : ∀ x : ℝ, g (2 * π * x) = f (AddCircle.toCircle (x : UnitAddCircle) : ℂ) := fun x => by
    dsimp only [g]; congr 1
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1; push_cast; ring
  simp_rw [hcircle]
  change ∫ x in Set.Ioc (0 : ℝ) 1, f (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
    ∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t : ℂ) ∂AddCircle.haarAddCircle
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have h := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
    (fun t : UnitAddCircle => f (AddCircle.toCircle t : ℂ))
  rwa [zero_add] at h

private def modelW (w : ℂ) : ℂ[X] := 1 + C w * X + C w * X ^ 2

private def modelLogCont (w : ℂ) : ℝ :=
  Real.arsinh (√((-3 + √(9 + 64 * (‖w - 1‖ / 4) ^ 2)) / 8))

private lemma modelLogCont_continuous : Continuous modelLogCont := by
  have hp_c : Continuous (fun w : ℂ => ‖w - 1‖ / 4) :=
    ((continuous_id.sub continuous_const).norm).div_const 4
  exact Real.continuous_arsinh.comp (Real.continuous_sqrt.comp
    ((continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (hp_c.pow 2))))).div_const 8))

private lemma modelW_logMahler_eq {w : ℂ} (hw : ‖w‖ = 1) :
    Real.log (modelW w).mahlerMeasure = modelLogCont w := by
  by_cases hw1 : w = 1
  · subst hw1
    have hW1 : modelW 1 = 1 + X + X ^ 2 := by simp [modelW]
    have hM1 : (1 + X + X ^ 2 : ℂ[X]).mahlerMeasure = 1 := by
      let ζ : ℂ := Complex.exp ((2 * π / 3 : ℝ) * Complex.I)
      have hζ3 : ζ ^ 3 = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
        have : (3 : ℕ) * (((2 * π / 3 : ℝ) : ℂ) * Complex.I) = 2 * (π : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        have hre := congrArg Complex.re h1
        dsimp only [ζ] at hre
        rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
        have hcos : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
          rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        linarith
      have hquad : 1 + ζ + ζ ^ 2 = 0 := by
        have h0 : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination hζ3
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ_ne1)
      have hfac : (1 + X + X ^ 2 : ℂ[X]) = (X - C ζ) * (X - C (ζ ^ 2)) := by
        have hsum : ζ + ζ ^ 2 = -1 := by linear_combination hquad
        have hprod : ζ * ζ ^ 2 = 1 := by linear_combination hζ3
        calc (1 + X + X ^ 2 : ℂ[X])
            = X ^ 2 - C (-1 : ℂ) * X + C (1 : ℂ) := by simp; ring
          _ = X ^ 2 - C (ζ + ζ ^ 2) * X + C (ζ * ζ ^ 2) := by rw [hsum, hprod]
          _ = (X - C ζ) * (X - C (ζ ^ 2)) := by simp only [map_add, map_mul]; ring
      have hζn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
        Polynomial.mahlerMeasure_X_sub_C, hζn, norm_pow, hζn, one_pow, max_self, mul_one]
    rw [hW1, hM1, Real.log_one]
    dsimp only [modelLogCont]
    have h9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [h9]
  · have hid := model_quadratic_identities hw norm_one hw1
    have hW_eq : (1 + C w * X + C (w * 1) * X ^ 2 : ℂ[X]) = modelW w := by simp [modelW]
    dsimp only at hid
    rw [hW_eq] at hid
    set m0 := Real.log (modelW w).mahlerMeasure
    set s0 := Real.sinh m0
    set c0_ := Real.cosh m0
    set p0 := ‖w - 1‖ / 4
    have hs0_pos : 0 < s0 := hid.2.1
    have hc0_sq : c0_ ^ 2 = 1 + s0 ^ 2 := hid.2.2.2.2.1
    have hδ0_sq : (√(1 - (p0 / s0) ^ 2)) ^ 2 = 1 - (p0 / s0) ^ 2 := hid.2.2.2.2.2.1
    have hB_eq : ‖((1 : ℂ) ^ 2 - w ^ 2) / 2‖ = 8 * c0_ * p0 * √(1 - (p0 / s0) ^ 2) :=
      hid.2.2.2.2.2.2.2
    have hpara : ‖(1 : ℂ) + w‖ ^ 2 + ‖w - 1‖ ^ 2 = 4 := by
      have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith
    have hB_sq : ‖((1 : ℂ) ^ 2 - w ^ 2) / 2‖ ^ 2 = 4 * p0 ^ 2 * (4 - 16 * p0 ^ 2) := by
      have hfac : ((1 : ℂ) ^ 2 - w ^ 2) / 2 = -((w - 1) * (1 + w)) / 2 := by ring
      rw [hfac, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
      have hp16 : ‖w - 1‖ ^ 2 = 16 * p0 ^ 2 := by dsimp only [p0]; ring
      have hadd : ‖(1 : ℂ) + w‖ ^ 2 = 4 - 16 * p0 ^ 2 := by linarith
      rw [hp16, hadd]; ring
    have hB_sq2 : ‖((1 : ℂ) ^ 2 - w ^ 2) / 2‖ ^ 2 = 64 * c0_ ^ 2 * p0 ^ 2 * (1 - (p0 / s0) ^ 2) := by
      rw [hB_eq, mul_pow, mul_pow, mul_pow, hδ0_sq]; ring
    have hp0_pos : 0 < p0 := hid.1
    have hquad_s0 : 4 * s0 ^ 4 + 3 * s0 ^ 2 - 4 * p0 ^ 2 = 0 := by
      have h1 : 4 - 16 * p0 ^ 2 = 16 * c0_ ^ 2 * (1 - (p0 / s0) ^ 2) := by
        apply mul_left_cancel₀ (show (4 * p0 ^ 2 : ℝ) ≠ 0 by positivity)
        linarith only [hB_sq, hB_sq2]
      rw [hc0_sq, div_pow p0 s0] at h1
      have hs2_ne : s0 ^ 2 ≠ 0 := (sq_pos_of_pos hs0_pos).ne'
      have h2 := congrArg (fun x => x * s0 ^ 2) h1
      have hsimp : 16 * (1 + s0 ^ 2) * (1 - p0 ^ 2 / s0 ^ 2) * s0 ^ 2 =
          16 * (1 + s0 ^ 2) * (s0 ^ 2 - p0 ^ 2) := by field_simp [hs2_ne]
      rw [hsimp] at h2
      have hfac : (4 * s0 ^ 4 + 3 * s0 ^ 2 - 4 * p0 ^ 2) * 4 = 0 := by nlinarith only [h2]
      linarith only [hfac]
    have hs0_sq_val : s0 ^ 2 = (-3 + √(9 + 64 * p0 ^ 2)) / 8 := by
      have hsq : (8 * s0 ^ 2 + 3) ^ 2 = 9 + 64 * p0 ^ 2 := by nlinarith only [hquad_s0]
      have hpos : 0 ≤ 8 * s0 ^ 2 + 3 := by positivity
      have hrt : 8 * s0 ^ 2 + 3 = √(9 + 64 * p0 ^ 2) := by
        rw [← hsq, Real.sqrt_sq hpos]
      linarith only [hrt]
    have hs0_val : s0 = √((-3 + √(9 + 64 * p0 ^ 2)) / 8) := by
      rw [← hs0_sq_val, Real.sqrt_sq hs0_pos.le]
    dsimp only [modelLogCont]
    rw [← hs0_val]
    exact (Real.arsinh_sinh m0).symm

private lemma integral_modelLogCont_eq_log_rho :
    (∫ s : UnitAddCircle, modelLogCont (AddCircle.toCircle s : ℂ)) = Real.log rho := by
  let P_mod : Laurent (Index 2) :=
    AddMonoidAlgebra.single (toLex ![0, 0]) 1 +
      AddMonoidAlgebra.single (toLex ![1, 1]) 1 +
      AddMonoidAlgebra.single (toLex ![2, 1]) 1
  have hPmod_ne : P_mod ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Laurent (Index 2) => R.coeff (toLex ![0, 0])) h0
    have hne1 : toLex ![(0 : ℤ), 0] ≠ toLex ![(1 : ℤ), 1] := fun h => by
      have := congrFun (congrArg ofLex h) 0; simp at this
    have hne2 : toLex ![(0 : ℤ), 0] ≠ toLex ![(2 : ℤ), 1] := fun h => by
      have := congrFun (congrArg ofLex h) 0; simp at this
    dsimp only [P_mod] at hc
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      add_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply,
      Finsupp.single_apply, zero_apply,
      ite_eq_left rfl, ite_eq_right hne1, ite_eq_right hne2, add_zero, add_zero] at hc
    exact one_ne_zero hc
  have hPmod_nn : ∀ v ∈ P_mod.coeff.support, 0 ≤ headIdx v := by
    intro v hv
    dsimp only [P_mod] at hv
    have hsub := Finsupp.support_add hv
    rcases Finset.mem_union.mp hsub with h12 | h3
    · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
      · rw [Finsupp.mem_support_iff] at h1
        change (AddMonoidAlgebra.single (toLex ![(0 : ℤ), 0]) (1 : ℤ)).coeff v ≠ 0 at h1
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
        have heq : v = toLex ![(0 : ℤ), 0] := by by_contra hne; exact h1 (ite_eq_right hne)
        rw [heq]; simp [headIdx]
      · rw [Finsupp.mem_support_iff] at h2
        change (AddMonoidAlgebra.single (toLex ![(1 : ℤ), 1]) (1 : ℤ)).coeff v ≠ 0 at h2
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
        have heq : v = toLex ![(1 : ℤ), 1] := by by_contra hne; exact h2 (ite_eq_right hne)
        rw [heq]; simp [headIdx]
    · rw [Finsupp.mem_support_iff] at h3
      change (AddMonoidAlgebra.single (toLex ![(2 : ℤ), 1]) (1 : ℤ)).coeff v ≠ 0 at h3
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h3
      have heq : v = toLex ![(2 : ℤ), 1] := by by_contra hne; exact h3 (ite_eq_right hne)
      rw [heq]; simp [headIdx]
  have hPmod_eval : ∀ x : Torus 2,
      torusEval P_mod x = 1 + (AddCircle.toCircle (x 0) : ℂ) * (AddCircle.toCircle (x 1) : ℂ) +
        (AddCircle.toCircle (x 0) : ℂ) ^ 2 * (AddCircle.toCircle (x 1) : ℂ) := fun x => by
    dsimp only [P_mod]
    rw [← evalHom_apply, map_add, map_add, evalHom_apply, evalHom_apply, evalHom_apply,
      torusEval_single, torusEval_single, torusEval_single]
    have hc0 : charF (toLex ![(0 : ℤ), 0]) x = 1 := by
      have : toLex ![(0 : ℤ), 0] = (0 : Index 2) := by apply ofLex.injective; ext i; fin_cases i <;> rfl
      rw [this, char_zero]
    have hc1 : charF (toLex ![(1 : ℤ), 1]) x =
        (AddCircle.toCircle (x 0) : ℂ) * (AddCircle.toCircle (x 1) : ℂ) := by
      change ∏ j : Fin 2, (AddCircle.toCircle (ofLex (toLex ![(1 : ℤ), 1]) j • x j) : ℂ) = _
      rw [Fin.prod_univ_two]; simp
    have hc2 : charF (toLex ![(2 : ℤ), 1]) x =
        (AddCircle.toCircle (x 0) : ℂ) ^ 2 * (AddCircle.toCircle (x 1) : ℂ) := by
      change ∏ j : Fin 2, (AddCircle.toCircle (ofLex (toLex ![(2 : ℤ), 1]) j • x j) : ℂ) = _
      rw [Fin.prod_univ_two]; simp [two_zsmul, AddCircle.toCircle_add, Circle.coe_mul, sq]
    rw [hc0, hc1, hc2]; simp
  have h1 : logMeasure P_mod = ∫ s : UnitAddCircle, modelLogCont (AddCircle.toCircle s : ℂ) := by
    have hfub := (logMeasure_eq_integral_fiberLog hPmod_ne hPmod_nn).2
    rw [hfub]
    let e1 : Torus 1 ≃ᵐ UnitAddCircle := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
    have hmp1 := MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
    have hfib_eq : ∀ y : Torus 1, fiberLog P_mod y = modelLogCont (AddCircle.toCircle (e1 y) : ℂ) := fun y => by
      have hpoly : fiberPoly P_mod y = modelW (AddCircle.toCircle (e1 y) : ℂ) := by
        have hlayer_ev : ∀ r : ℕ, torusEval (layer P_mod r) y =
            if r = 0 then (1 : ℂ)
            else if r = 1 then (AddCircle.toCircle (e1 y) : ℂ)
            else if r = 2 then (AddCircle.toCircle (e1 y) : ℂ)
            else 0 := fun r => by
          have hlay : layer P_mod r =
              if r = 0 then AddMonoidAlgebra.single (idx1 0) (1 : ℤ)
              else if r = 1 then AddMonoidAlgebra.single (idx1 1) (1 : ℤ)
              else if r = 2 then AddMonoidAlgebra.single (idx1 1) (1 : ℤ)
              else 0 := by
            ext u
            rw [layer_coeff]
            have hu : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
            rw [hu]
            set k := ofLex u 0
            dsimp only [P_mod]
            rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
              AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
              add_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply,
              Finsupp.single_apply]
            have heq_iff : ∀ a b : ℤ, (consIdx (r : ℤ) (idx1 k) = toLex ![a, b]) ↔ ((r : ℤ) = a ∧ k = b) := by
              intro a b; constructor
              · intro h
                have h0 := congrFun (congrArg ofLex h) 0
                have h1 := congrFun (congrArg ofLex h) 1
                exact ⟨h0, h1⟩
              · rintro ⟨h0, h1⟩
                apply ofLex.injective; ext i; fin_cases i
                · exact h0
                · exact h1
            have hidx_iff : ∀ b : ℤ, (idx1 k = idx1 b) ↔ k = b := fun b => by
              constructor
              · intro h; exact congrFun (congrArg ofLex h) 0
              · intro h; rw [h]
            simp only [heq_iff]
            rcases r with _ | _ | _ | r'
            · simp only [Nat.cast_zero, true_and, zero_ne_one, false_and, ↓reduceIte, add_zero]
              norm_num
              rw [Finsupp.single_apply]; simp only [hidx_iff]
            · simp only [Nat.cast_one, one_ne_zero, false_and, true_and, ↓reduceIte, zero_add]
              norm_num
              rw [Finsupp.single_apply]; simp only [hidx_iff]
            · simp only [↓reduceIte]
              norm_num
              rw [Finsupp.single_apply]; simp only [hidx_iff]
            · have h0 : ((r' + 3 : ℕ) : ℤ) ≠ 0 := by omega
              have h1 : ((r' + 3 : ℕ) : ℤ) ≠ 1 := by omega
              have h2 : ((r' + 3 : ℕ) : ℤ) ≠ 2 := by omega
              simp only [h0, h1, h2, false_and, ↓reduceIte, add_zero,
                show r' + 3 ≠ 0 by omega, show r' + 3 ≠ 1 by omega, show r' + 3 ≠ 2 by omega]
              rfl
          rw [hlay]
          split_ifs
          · rw [torusEval_single, show idx1 0 = 0 from (idx1_eq_zero_iff 0).mpr rfl, char_zero, Int.cast_one, mul_one]
          · rw [torusEval_single, Int.cast_one, one_mul]
            change (∏ j : Fin 1, (AddCircle.toCircle (ofLex (idx1 1) j • y j) : ℂ)) = _
            rw [Fin.prod_univ_one]; simp [e1, idx1]
          · rw [torusEval_single, Int.cast_one, one_mul]
            change (∏ j : Fin 1, (AddCircle.toCircle (ofLex (idx1 1) j • y j) : ℂ)) = _
            rw [Fin.prod_univ_one]; simp [e1, idx1]
          · rw [← evalHom_apply, map_zero]
        apply AddMonoidAlgebra.ext; ext n
        rw [fiberPoly_coeff hPmod_nn y n, hlayer_ev n]
        dsimp only [modelW]
        rcases n with _ | _ | _ | n' <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
      dsimp only [fiberLog]
      rw [hpoly, modelW_logMahler_eq (Circle.norm_coe _)]
    calc (∫ y : Torus 1, fiberLog P_mod y)
        = ∫ y : Torus 1, modelLogCont (AddCircle.toCircle (e1 y) : ℂ) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hfib_eq)
      _ = ∫ s : UnitAddCircle, modelLogCont (AddCircle.toCircle s : ℂ) :=
          hmp1.integral_comp' (g := fun s => modelLogCont (AddCircle.toCircle s : ℂ))
  have h2 : logMeasure P_mod = Real.log rho := by
    have hint := (log_integrable hPmod_ne).1
    rw [logMeasure]
    let e : Torus 2 ≃ᵐ UnitAddCircle × UnitAddCircle := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e (volume : Measure (Torus 2)) (volume.prod volume) :=
      volume_preserving_finTwoArrow UnitAddCircle
    let g (p : UnitAddCircle × UnitAddCircle) : ℝ :=
      Real.log ‖1 + (AddCircle.toCircle p.1 : ℂ) * (AddCircle.toCircle p.2 : ℂ) +
        (AddCircle.toCircle p.1 : ℂ) ^ 2 * (AddCircle.toCircle p.2 : ℂ)‖
    have hcomp : ∀ x : Torus 2, Real.log ‖torusEval P_mod x‖ = g (e x) := fun x => by
      simp only [g, e, MeasurableEquiv.finTwoArrow_apply, hPmod_eval]
    simp_rw [hcomp]
    rw [hmp.integral_comp e.measurableEmbedding]
    have hint_prod : Integrable g (volume.prod volume) := by
      rw [← hmp.integrable_comp_emb e.measurableEmbedding]
      change Integrable (fun x : Torus 2 => g (e x)) volume
      simpa only [← hcomp] using hint
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hinner : ∀ u : UnitAddCircle,
        (∫ v : UnitAddCircle, g (u, v)) = posLog ‖(1 : ℂ) + (AddCircle.toCircle u : ℂ)‖ := fun u => by
      set z := (AddCircle.toCircle u : ℂ)
      have hzn : ‖z‖ = 1 := Circle.norm_coe _
      have hfac : ∀ v : UnitAddCircle,
          g (u, v) = Real.log ‖(1 : ℂ) + (z * (1 + z)) * (AddCircle.toCircle v : ℂ)‖ := fun v => by
        dsimp only [g, z]; congr 2; ring
      simp_rw [hfac]
      rw [← circleAverage_eq_integral_unitAddCircle (fun y : ℂ => Real.log ‖(1 : ℂ) + (z * (1 + z)) * y‖)]
      by_cases hc0 : z * (1 + z) = 0
      · rw [hc0]
        have h1z : (1 : ℂ) + z = 0 := by
          have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
          exact (mul_eq_zero.mp hc0).resolve_left hz_ne
        rw [h1z, norm_zero, posLog_zero]
        simp [circleAverage_const]
      · have hlm : (1 + C (z * (1 + z)) * X : ℂ[X]).logMahlerMeasure = posLog ‖(1 : ℂ) + z‖ := by
          set c : ℂ := z * (1 + z)
          have hfacP : (1 + C c * X : ℂ[X]) = C c * (X - C (-c⁻¹)) := by
            rw [mul_sub, map_neg, mul_neg, sub_neg_eq_add, ← C_mul, mul_inv_cancel₀ hc0, map_one, add_comm]
          have hMc : (C c : ℂ[X]).mahlerMeasure = ‖c‖ := by
            rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Polynomial.leadingCoeff_C,
              Polynomial.roots_C, Multiset.map_zero, Multiset.prod_zero, mul_one]
          have hM : (1 + C c * X : ℂ[X]).mahlerMeasure = max 1 ‖c‖ := by
            rw [hfacP, Polynomial.mahlerMeasure_mul, hMc, Polynomial.mahlerMeasure_X_sub_C,
              norm_neg, norm_inv]
            have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
            rw [mul_max_of_nonneg _ _ hcn.le, mul_one, mul_inv_cancel₀ hcn.ne', max_comm]
          have hcn_eq : ‖c‖ = ‖(1 : ℂ) + z‖ := by dsimp only [c]; rw [norm_mul, hzn, one_mul]
          rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hM, hcn_eq, posLog]
          have ha_pos : 0 < ‖(1 : ℂ) + z‖ := by
            have hne : (1 : ℂ) + z ≠ 0 := fun h0 => hc0 (by dsimp only [c]; rw [h0, mul_zero])
            exact norm_pos_iff.mpr hne
          rcases le_or_gt 1 ‖(1 : ℂ) + z‖ with hge | hlt
          · rw [max_eq_right hge, max_eq_right (Real.log_nonneg hge)]
          · rw [max_eq_left hlt.le, Real.log_one, max_eq_left (Real.log_nonpos ha_pos.le hlt.le)]
        simpa [Polynomial.logMahlerMeasure_def] using hlm
    simp_rw [hinner]
    rw [← circleAverage_eq_integral_unitAddCircle (fun x : ℂ => posLog ‖(1 : ℂ) + x‖), rho_jensen, Real.log_exp]
  rw [← h1, h2]

private lemma logMahler_quad_rot {α₀ γ₀ : ℂ} (hγn : ‖γ₀‖ = 1) :
    Real.log (1 + C α₀ * X + C (α₀ * γ₀) * X ^ 2).mahlerMeasure =
      Real.log (modelW (α₀ / γ₀)).mahlerMeasure := by
  have hγ_ne : γ₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hγn; norm_num at hγn
  set P1 : ℂ[X] := 1 + C α₀ * X + C (α₀ * γ₀) * X ^ 2
  set P2 : ℂ[X] := modelW (α₀ / γ₀)
  rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
  have hP_eval : ∀ z : ℂ, P1.eval (γ₀⁻¹ * z) = P2.eval z := fun z => by
    dsimp only [P1, P2, modelW]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    field_simp [hγ_ne]
  rw [circleAverage_eq_integral_unitAddCircle, circleAverage_eq_integral_unitAddCircle]
  let β : UnitAddCircle := ((Complex.arg γ₀⁻¹ / (2 * π) : ℝ) : UnitAddCircle)
  have hβ : (AddCircle.toCircle β : ℂ) = γ₀⁻¹ := by
    dsimp only [β]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have harg : (↑(2 * π / (1 : ℝ) * (Complex.arg γ₀⁻¹ / (2 * π))) : ℂ) * Complex.I =
        (Complex.arg γ₀⁻¹ : ℂ) * Complex.I := by
      congr 1; exact_mod_cast (by field_simp [pi_ne_zero] : 2 * π / (1 : ℝ) * (Complex.arg γ₀⁻¹ / (2 * π)) = Complex.arg γ₀⁻¹)
    rw [harg]
    have h1 := Complex.norm_mul_exp_arg_mul_I γ₀⁻¹
    rw [norm_inv, hγn, inv_one, Complex.ofReal_one, one_mul] at h1
    exact h1
  conv_lhs => rw [← MeasureTheory.integral_add_right_eq_self _ β]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [AddCircle.toCircle_add, Circle.coe_mul, hβ, mul_comm, hP_eval]

/-- Integrating the model fiber log-measure `log M(1 + α(y) z + α(y) γ(y) z²)` over `y : Torus m`
is integrable and equals `Real.log rho`, whenever `α = s₁ charF v₁`, `γ = s₂ charF v₂` with `v₁ ≠ v₂`. -/
lemma integral_model_logMeasure_eq_log_rho {m : ℕ}
    {v₁ v₂ : Index m} {s₁ s₂ : ℤ}
    (hv12 : v₁ ≠ v₂) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1) :
    let α : Torus m → ℂ := fun y => (s₁ : ℂ) * charF v₁ y
    let γ : Torus m → ℂ := fun y => (s₂ : ℂ) * charF v₂ y
    Integrable (fun y : Torus m => Real.log (1 + C (α y) * X + C (α y * γ y) * X ^ 2).mahlerMeasure) volume ∧
    (∫ y : Torus m, Real.log (1 + C (α y) * X + C (α y * γ y) * X ^ 2).mahlerMeasure) =
      Real.log rho := by
  intro α γ
  let c0 : ℂ := ((s₁ * s₂ : ℤ) : ℂ)
  have hs1n : ‖(s₁ : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hs₁
  have hs2n : ‖(s₂ : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hs₂
  have hc0_norm : ‖c0‖ = 1 := by
    dsimp only [c0]; rw [Complex.norm_intCast]; push_cast; rw [abs_mul]
    have h1 : |(s₁ : ℝ)| = 1 := by exact_mod_cast hs₁
    have h2 : |(s₂ : ℝ)| = 1 := by exact_mod_cast hs₂
    rw [h1, h2, mul_one]
  have hs2_sq : (s₂ : ℂ) * (s₂ : ℂ) = 1 := by
    have : s₂ * s₂ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₂ with h | h <;> simp [h]
    exact_mod_cast this
  have hfun : (fun y : Torus m => Real.log (1 + C (α y) * X + C (α y * γ y) * X ^ 2).mahlerMeasure) =
      (fun y : Torus m => modelLogCont (c0 * charF (v₁ - v₂) y)) := by
    funext y
    have hγn : ‖γ y‖ = 1 := by dsimp only [γ]; rw [norm_mul, hs2n, char_norm, mul_one]
    have hγ_ne : γ y ≠ 0 := by intro h0; rw [h0, norm_zero] at hγn; norm_num at hγn
    have hα_div_γ : α y / γ y = c0 * charF (v₁ - v₂) y := by
      dsimp only [α, γ, c0]
      have hch : charF (v₁ - v₂) y * charF v₂ y = charF v₁ y := by
        rw [← char_add, sub_add_cancel]
      rw [div_eq_iff hγ_ne]; push_cast
      calc (s₁ : ℂ) * charF v₁ y
          = (s₁ : ℂ) * ((s₂ : ℂ) * (s₂ : ℂ)) * (charF (v₁ - v₂) y * charF v₂ y) := by
            rw [hs2_sq, mul_one, hch]
        _ = (s₁ : ℂ) * (s₂ : ℂ) * charF (v₁ - v₂) y * ((s₂ : ℂ) * charF v₂ y) := by ring
    rw [logMahler_quad_rot hγn, hα_div_γ]
    exact modelW_logMahler_eq (by rw [norm_mul, hc0_norm, char_norm, mul_one])
  rw [hfun]
  have hcont : Continuous (fun y : Torus m => modelLogCont (c0 * charF (v₁ - v₂) y)) :=
    modelLogCont_continuous.comp (continuous_const.mul (charF (v₁ - v₂)).continuous)
  have hbd : ∀ y : Torus m, ‖modelLogCont (c0 * charF (v₁ - v₂) y)‖ ≤ Real.arsinh 1 := fun y => by
    have hw : ‖c0 * charF (v₁ - v₂) y‖ = 1 := by rw [norm_mul, hc0_norm, char_norm, mul_one]
    have hsub : ‖c0 * charF (v₁ - v₂) y - 1‖ ≤ 2 := by
      calc ‖c0 * charF (v₁ - v₂) y - 1‖
          ≤ ‖c0 * charF (v₁ - v₂) y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hw, norm_one]; norm_num
    have harg_nn : 0 ≤ √((-3 + √(9 + 64 * (‖c0 * charF (v₁ - v₂) y - 1‖ / 4) ^ 2)) / 8) :=
      Real.sqrt_nonneg _
    have harg_le : √((-3 + √(9 + 64 * (‖c0 * charF (v₁ - v₂) y - 1‖ / 4) ^ 2)) / 8) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have hsq : (‖c0 * charF (v₁ - v₂) y - 1‖ / 4) ^ 2 ≤ 1 / 4 := by
        have hnn : 0 ≤ ‖c0 * charF (v₁ - v₂) y - 1‖ := norm_nonneg _
        nlinarith only [hsub, hnn]
      have hrt : √(9 + 64 * (‖c0 * charF (v₁ - v₂) y - 1‖ / 4) ^ 2) ≤ 5 := by
        rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith only [hsq])
      linarith only [hrt]
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      dsimp only [modelLogCont]
      rw [← Real.arsinh_zero]
      exact Real.arsinh_strictMono.monotone harg_nn)]
    exact Real.arsinh_strictMono.monotone harg_le
  refine ⟨MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable (Real.arsinh 1)
    (Filter.Eventually.of_forall hbd), ?_⟩
  rw [integral_comp_charF_eq (g := modelLogCont) (sub_ne_zero.mpr hv12) hc0_norm modelLogCont_continuous,
    integral_modelLogCont_eq_log_rho]

/-- **Draft 27 Theorem `th:min` (Multivariate Lower Bound)**:
For any nonzero `P : Laurent (Index s)` coprime to its reciprocal `FirstLimit.Sparse.invert P`
with Newton polytope dimension `2 ≤ newtonDim P`, we have `Real.log rho ≤ logMeasure P`. -/
theorem multivariate_lower_bound {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P))
    (hdim : 2 ≤ newtonDim P) :
    Real.log rho ≤ logMeasure P := by
  by_contra hlt
  push Not at hlt
  -- Step 1: Coordinate system from `good_matched_direction` (Draft 27 Section 2).
  obtain ⟨m, F, G, j, _hm1, hj1, hF0, _hG0, hF_nn, hG_nn, hF_log, hnorm_eq, _hFG_cop,
    hA0, heq_lt, hD_ne, hnot_mon⟩ := good_matched_direction hP hcop hdim hlt.le
  have hF_le : logMeasure F ≤ Real.log rho := hF_log.le.trans hlt.le
  -- Step 2: Binomial first difference `d = s₁ Y^{v₁} + s₂ Y^{v₂}` and slack `< 0.013` (Draft 27 Section 3).
  obtain ⟨v₁, v₂, s₁, s₂, hv12, hs₁, hs₂, hD_eq, hufn_int, hufn_nn, hslack⟩ :=
    first_layer_binomial hj1 hF0 hF_nn hG_nn hnorm_eq hF_le hA0 heq_lt hD_ne hnot_mon
  -- Step 3: Clear intermediate coefficients `j + 1, ..., 2j - 1` (Draft 27 Section 4).
  have hinter := lemma_inter hj1 hF0 hF_nn hG_nn hnorm_eq hF_le hA0 heq_lt hv12 hs₁ hs₂
    hD_eq hufn_int hufn_nn hslack
  -- Step 4: Discrete coefficient test + opposite signs (Draft 27 Section 5).
  obtain ⟨ε, hε, hB_struct⟩ := second_coeff_structure hj1 hF0 hF_nn hG_nn hnorm_eq hF_le
    hA0 heq_lt hv12 hs₁ hs₂ hD_eq hinter hufn_int hufn_nn hslack
  -- Step 5: Sharp comparison with quadratic model `W₁(z) = 1 + α z + α γ z²` (Draft 27 Section 6)!
  -- Choose `(α_v, α_s, γ_v, γ_s)` according to `ε = -1` vs `ε = 1` so `d = α - γ` and `B = (γ^2 - α^2)/2`.
  have hpair : ∃ (u₁ u₂ : Index m) (t₁ t₂ : ℤ),
      u₁ ≠ u₂ ∧ |t₁| = 1 ∧ |t₂| = 1 ∧
      AddMonoidAlgebra.single u₁ t₁ - AddMonoidAlgebra.single u₂ t₂ =
        AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂ ∧
      layer F j - layer G j =
        (AddMonoidAlgebra.single u₁ t₁ - AddMonoidAlgebra.single u₂ t₂) * layer F 0 ∧
      (2 : ℤ) • (layer F (2 * j) - layer G (2 * j) -
        (AddMonoidAlgebra.single u₁ t₁ - AddMonoidAlgebra.single u₂ t₂) * layer G j) =
      ((AddMonoidAlgebra.single u₁ t₁ - AddMonoidAlgebra.single u₂ t₂) ^ 2 +
        AddMonoidAlgebra.single (u₂ + u₂) 1 - AddMonoidAlgebra.single (u₁ + u₁) 1) * layer F 0 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with rfl | rfl
    · -- `ε = 1`: take `(u₁, t₁) = (v₂, s₂)`, `(u₂, t₂) = (v₁, -s₁)`.
      have hd : AddMonoidAlgebra.single v₂ s₂ - AddMonoidAlgebra.single v₁ (-s₁) =
          AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂ := by
        rw [AddMonoidAlgebra.single_neg, sub_neg_eq_add, add_comm]
      refine ⟨v₂, v₁, s₂, -s₁, hv12.symm, hs₂, by rw [abs_neg]; exact hs₁, hd, ?_, ?_⟩
      · rw [hd, hD_eq]
      · rw [hd, hB_struct]; congr 1
        rw [AddMonoidAlgebra.single_neg]; abel
    · -- `ε = -1`: take `(u₁, t₁) = (v₁, s₁)`, `(u₂, t₂) = (v₂, -s₂)`.
      have hd : AddMonoidAlgebra.single v₁ s₁ - AddMonoidAlgebra.single v₂ (-s₂) =
          AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂ := by
        rw [AddMonoidAlgebra.single_neg, sub_neg_eq_add]
      refine ⟨v₁, v₂, s₁, -s₂, hv12, hs₁, by rw [abs_neg]; exact hs₂, hd, ?_, ?_⟩
      · rw [hd, hD_eq]
      · rw [hd, hB_struct]; congr 1
        rw [neg_neg, AddMonoidAlgebra.single_neg]; abel
  obtain ⟨u₁, u₂, t₁, t₂, hu12, ht₁, ht₂, hd_same, hD_ag, hB_ag⟩ := hpair
  set A := layer F 0
  set d_ag : Laurent (Index m) := AddMonoidAlgebra.single u₁ t₁ - AddMonoidAlgebra.single u₂ t₂
  let α : Torus m → ℂ := fun y => (t₁ : ℂ) * charF u₁ y
  let γ : Torus m → ℂ := fun y => (t₂ : ℂ) * charF u₂ y
  let m0_fn : Torus m → ℝ := fun y =>
    Real.log (1 + C (α y) * X + C (α y * γ y) * X ^ 2).mahlerMeasure
  let m_fn : Torus m → ℝ := fun y => fiberLog F y - Real.log ‖torusEval A y‖
  have hA_int := (log_integrable hA0).1
  have hA_ae := (log_integrable hA0).2
  have hd_ne0 : d_ag ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Laurent (Index m) => R.coeff u₁) h0
    change (Finsupp.single u₁ t₁ - Finsupp.single u₂ t₂ : Index m →₀ ℤ) u₁ = (0 : Index m →₀ ℤ) u₁ at hc
    rw [sub_apply, Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl,
      ite_eq_right hu12, sub_zero, zero_apply] at hc
    rw [hc, abs_zero] at ht₁; norm_num at ht₁
  have hd_ae := (log_integrable hd_ne0).2
  obtain ⟨hℓ_int, hF_fub⟩ := logMeasure_eq_integral_fiberLog hF0 hF_nn
  -- Pointwise a.e. comparison `m0_fn y ≤ m_fn y` via `Estimates.fiber_comparison`!
  have hpt_cmp : ∀ᵐ y : Torus m, m0_fn y ≤ m_fn y := by
    filter_upwards [hA_ae, hd_ae] with y hyA hyd
    have hA_ne : torusEval A y ≠ 0 := norm_ne_zero_iff.mp hyA
    have hd_ne : torusEval d_ag y ≠ 0 := norm_ne_zero_iff.mp hyd
    have hαn : ‖α y‖ = 1 := by
      dsimp only [α]; rw [norm_mul, Complex.norm_intCast, char_norm, mul_one]; exact_mod_cast ht₁
    have hγn : ‖γ y‖ = 1 := by
      dsimp only [γ]; rw [norm_mul, Complex.norm_intCast, char_norm, mul_one]; exact_mod_cast ht₂
    have hd_ev : torusEval d_ag y = α y - γ y := by
      dsimp only [d_ag, α, γ]
      rw [← evalHom_apply, map_sub, evalHom_apply, evalHom_apply, torusEval_single, torusEval_single]
    have hα_ne_γ : α y ≠ γ y := sub_ne_zero.mp (hd_ev ▸ hd_ne)
    set P_y := fiberPoly F y
    set Q_y := fiberPoly G y
    have hP0 : P_y.coeff 0 ≠ 0 := by rwa [fiberPoly_coeff hF_nn y 0]
    have hPQ_lt : ∀ i < j, P_y.coeff i = Q_y.coeff i := fun i hi => by
      rw [fiberPoly_coeff hF_nn y i, fiberPoly_coeff hG_nn y i, heq_lt i hi]
    have hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P_y.eval z‖ = ‖Q_y.eval z‖ := fun z hz =>
      fiberPoly_eval_norm_eq hF_nn hG_nn hnorm_eq y hz
    have hd_poly : P_y.coeff j - Q_y.coeff j = P_y.coeff 0 * (α y - γ y) := by
      rw [← hd_ev, fiberPoly_coeff hF_nn y j, fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
      have h1 : torusEval (layer F j) y - torusEval (layer G j) y = torusEval (layer F j - layer G j) y := by
        rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_sub]
      rw [h1, hD_ag, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply, mul_comm]
    have hinter_poly : ∀ i, 1 ≤ i → i < j →
        P_y.coeff (j + i) - Q_y.coeff (j + i) - (α y - γ y) * Q_y.coeff i = 0 := by
      intro i hi1 hij
      rw [← hd_ev, fiberPoly_coeff hF_nn y (j + i), fiberPoly_coeff hG_nn y (j + i), fiberPoly_coeff hG_nn y i]
      have h0 : layer F (j + i) - layer G (j + i) - d_ag * layer G i = 0 := by
        rw [hd_same]; exact hinter i hi1 hij
      have hev := congrArg (fun L => torusEval L y) h0
      simp only [← evalHom_apply, map_sub, map_mul, map_zero] at hev
      simpa only [evalHom_apply] using hev
    let B_val : ℂ := ((γ y) ^ 2 - (α y) ^ 2) / 2
    have hB_poly : P_y.coeff (2 * j) - Q_y.coeff (2 * j) - (α y - γ y) * Q_y.coeff j =
        P_y.coeff 0 * (B_val + (α y - γ y) ^ 2 / 2) := by
      rw [← hd_ev, fiberPoly_coeff hF_nn y (2 * j), fiberPoly_coeff hG_nn y (2 * j),
        fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
      have hev := congrArg (fun L => torusEval L y) hB_ag
      simp only [← evalHom_apply, zsmul_eq_mul, map_mul, map_add, map_sub, map_pow, map_intCast] at hev
      simp only [evalHom_apply, torusEval_single] at hev
      have hα2 : (α y) ^ 2 = charF (u₁ + u₁) y := by
        dsimp only [α]; rw [mul_pow, sq (charF u₁ y), ← char_add]
        have : (t₁ : ℂ) ^ 2 = 1 := by
          have : t₁ * t₁ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ht₁ with h | h <;> simp [h]
          rw [sq]; exact_mod_cast this
        rw [this, one_mul]
      have hγ2 : (γ y) ^ 2 = charF (u₂ + u₂) y := by
        dsimp only [γ]; rw [mul_pow, sq (charF u₂ y), ← char_add]
        have : (t₂ : ℂ) ^ 2 = 1 := by
          have : t₂ * t₂ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ht₂ with h | h <;> simp [h]
          rw [sq]; exact_mod_cast this
        rw [this, one_mul]
      dsimp only [B_val]
      rw [hα2, hγ2, hd_ev]
      rw [hd_ev] at hev
      push_cast at hev
      linear_combination hev / 2
    obtain ⟨hs_pos, hc_nn, _, hc2, v, w, u, r, hw, hp, hδ, hv, hu, hr, hB_sp⟩ :=
      fiber_second_coeff_schwarz_pick hj1 hP0 hPQ_lt hPQ_norm hd_poly (sub_ne_zero.mpr hα_ne_γ)
        hinter_poly hB_poly
    obtain ⟨hp_pos, hs0_pos, hp0, hc0_nn, hc02, hδ0_sq, hδ0_le, hmodel⟩ :=
      model_quadratic_identities hαn hγn hα_ne_γ
    have hs_cmp : Real.sinh (m0_fn y) ≤ Real.sinh (m_fn y) := by
      have hm_eq : Real.log P_y.mahlerMeasure - Real.log ‖P_y.coeff 0‖ = m_fn y := by
        dsimp only [m_fn, fiberLog, P_y]; rw [fiberPoly_coeff hF_nn y 0]
      rw [← hm_eq]
      exact fiber_comparison _ _ _ _ _ _ _ _ _ v w u r B_val
        hs_pos.le hc_nn hw hp hδ hv hc2 hu hr hB_sp
        hp_pos hs0_pos hp0 hc0_nn hc02 hδ0_sq hδ0_le hmodel
    exact Real.sinh_le_sinh.mp hs_cmp
  -- Integrate `m0_fn y ≤ m_fn y` over `Torus m`!
  obtain ⟨hm0_int, hm0_val⟩ := integral_model_logMeasure_eq_log_rho hu12 ht₁ ht₂
  have hm_int : Integrable m_fn volume := hℓ_int.sub hA_int
  have hint_le : (∫ y : Torus m, m0_fn y) ≤ ∫ y : Torus m, m_fn y :=
    MeasureTheory.integral_mono_ae hm0_int hm_int hpt_cmp
  have hm_val : (∫ y : Torus m, m_fn y) = logMeasure F - logMeasure A := by
    dsimp only [m_fn]; rw [MeasureTheory.integral_sub hℓ_int hA_int, ← hF_fub]; rfl
  have hA_nn : 0 ≤ logMeasure A := logMeasure_nonneg hA0
  linarith

end FirstLimit
