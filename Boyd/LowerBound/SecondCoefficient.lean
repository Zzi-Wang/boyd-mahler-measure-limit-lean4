module

public import Boyd.LowerBound.IntermediateLayers
public import Boyd.LowerBound.CoefficientEnvelope

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open Real Complex MeasureTheory Filter Topology UnitAddTorus Polynomial Manuscript.D23

namespace FirstLimit

/-!
# The Second Logarithmic Coefficient (`first_limit_second.tex`, Lemma `le:sharp`)

Connects `FirstLimit.schwarz_pick_second_coeff_norm` directly to `FirstLimit.sharp_envelope`
(and exports the exact Schwarz-Pick witnesses `(v, w, u, r)` for `Estimates.fiber_comparison`
in `Boyd/LowerBound/Multivariate.lean`), proving both the sharp two-branch envelope `eq:sharp` and the
uniform soft bound `eq:soft`:
`‖B‖ ^ 2 * exp (-3 * u) ≤ 128 * u * (p * c_x ^ 3 + 1 / 54)`.
-/

/-- Soft bound algebraic reduction from `FirstLimit.sharp_envelope` (`first_limit_second.tex`,
lines 41–49). -/
lemma soft_bound_of_envelope {p u s c B_norm : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hu0 : 0 ≤ u)
    (hs_eq : s = Real.sinh (Real.arsinh p + u))
    (hc_eq : c = Real.cosh (Real.arsinh p + u))
    (hB0 : 0 ≤ B_norm)
    (hbranch1 : √(1 - (p / s) ^ 2) ≤ c * (p / s) →
      B_norm ≤ 8 * c * p * √(1 - (p / s) ^ 2))
    (hbranch2 : c * (p / s) < √(1 - (p / s) ^ 2) →
      B_norm ≤ 4 * s * (1 + p ^ 2)) :
    B_norm ^ 2 * Real.exp (-3 * u) ≤ 128 * u * (p * (√(1 + p ^ 2)) ^ 3 + 1 / 54) := by
  set x := Real.arsinh p
  set cx := √(1 + p ^ 2)
  have hx0 : 0 ≤ x := Real.arsinh_nonneg_iff.mpr hp0.le
  have hcx_sq : cx ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hcx_ge1 : 1 ≤ cx := by
    dsimp only [cx]
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + p ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg p))
  have hcx_le : cx ^ 2 ≤ 5 / 4 := by rw [hcx_sq]; nlinarith
  have hsinh_x : Real.sinh x = p := Real.sinh_arsinh p
  have hcosh_x : Real.cosh x = cx := by
    dsimp only [x, cx]; rw [Real.cosh_arsinh, add_comm]
  have hp_le_s : p ≤ s := by
    rw [hs_eq, ← hsinh_x]; exact Real.sinh_le_sinh.mpr (by linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le hp0 hp_le_s
  have hc_ge1 : 1 ≤ c := by rw [hc_eq]; exact Real.one_le_cosh _
  have hc2 : c ^ 2 = 1 + s ^ 2 := by
    rw [hc_eq, hs_eq]; linarith [Real.cosh_sq_sub_sinh_sq (x + u)]
  set a := p / s
  have ha0 : 0 < a := div_pos hp0 hs_pos
  have ha1 : a ≤ 1 := (div_le_one hs_pos).mpr hp_le_s
  set δ := √(1 - a ^ 2)
  have hδ_sq : δ ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsp : s - p ≤ u * c := by
    rw [hs_eq, hc_eq, ← hsinh_x]; exact sinh_add_sub_le hx0 hu0
  have hc_le_exp : c ≤ Real.exp u * cx := by
    rw [hc_eq, ← hcosh_x]; exact cosh_add_le_exp_mul_cosh hx0 hu0
  by_cases hbr : δ ≤ c * a
  · -- First branch: `B_norm ≤ 8 * c * p * δ`.
    have hB := hbranch1 hbr
    have hBsq : B_norm ^ 2 ≤ 64 * c ^ 2 * (p ^ 2 * δ ^ 2) := by
      have h1 : B_norm ^ 2 ≤ (8 * c * p * δ) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      linarith [show (8 * c * p * δ) ^ 2 = 64 * c ^ 2 * (p ^ 2 * δ ^ 2) by ring]
    have hpδ2 : p ^ 2 * δ ^ 2 ≤ 2 * p * u * c := by
      rw [hδ_sq]
      have hid : p ^ 2 * (1 - a ^ 2) = p * a * (1 + a) * (s - p) := by
        dsimp only [a]; field_simp [hs_pos.ne']; ring
      rw [hid]
      have hpa : p * a * (1 + a) ≤ 2 * p := by nlinarith
      nlinarith [sub_nonneg.mpr hp_le_s]
    have h1 : B_norm ^ 2 ≤ 128 * u * p * c ^ 3 := by
      have h2 : 64 * c ^ 2 * (p ^ 2 * δ ^ 2) ≤ 64 * c ^ 2 * (2 * p * u * c) :=
        mul_le_mul_of_nonneg_left hpδ2 (by positivity)
      linarith [show 64 * c ^ 2 * (2 * p * u * c) = 128 * u * p * c ^ 3 by ring]
    have hc3 : c ^ 3 ≤ Real.exp (3 * u) * cx ^ 3 := by
      have h1 := pow_le_pow_left₀ (by linarith) hc_le_exp 3
      rw [mul_pow, ← Real.exp_natCast_mul] at h1
      simpa only [Nat.cast_ofNat] using h1
    have h2 : B_norm ^ 2 * Real.exp (-3 * u) ≤ 128 * u * p * cx ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left hc3 (by positivity))) (Real.exp_nonneg (-3 * u))
      have hexp_cancel : Real.exp (3 * u) * Real.exp (-3 * u) = 1 := by
        rw [← Real.exp_add]; simp
      calc B_norm ^ 2 * Real.exp (-3 * u)
          ≤ 128 * u * p * (Real.exp (3 * u) * cx ^ 3) * Real.exp (-3 * u) := hmul
        _ = 128 * u * p * cx ^ 3 * (Real.exp (3 * u) * Real.exp (-3 * u)) := by ring
        _ = 128 * u * p * cx ^ 3 := by rw [hexp_cancel, mul_one]
    have h3 : 0 ≤ 128 * u * (1 / 54 : ℝ) := by positivity
    linarith
  · -- Second branch: `c * a < δ`, so `√2 * p ≤ s` and `B_norm ≤ 4 * s * c_x ^ 2`.
    push Not at hbr
    have hB := hbranch2 hbr
    have hca_sq : c ^ 2 * a ^ 2 < 1 - a ^ 2 := by
      have h1 : (c * a) ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hbr (by positivity) (by norm_num)
      rw [mul_pow, hδ_sq] at h1; exact h1
    have h2a2 : 2 * a ^ 2 < 1 := by
      have : 2 * a ^ 2 + s ^ 2 * a ^ 2 < 1 := by nlinarith [hc2, sq_nonneg a]
      nlinarith [sq_nonneg (s * a)]
    have hsqrt2_p : √2 * p ≤ s := by
      have hsq : (√2 * p) ^ 2 ≤ s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : 2 * p ^ 2 < s ^ 2 := by
          have hmul := mul_lt_mul_of_pos_right h2a2 (sq_pos_of_pos hs_pos)
          have hlhs : 2 * a ^ 2 * s ^ 2 = 2 * p ^ 2 := by
            dsimp only [a]; field_simp [hs_pos.ne']
          linarith
        linarith
      nlinarith [hs_pos, Real.sqrt_nonneg 2]
    -- `(√2 - 1) * p ≤ u * c_x * exp u`, hence `p * exp (-u) ≤ (√2 + 1) * u * c_x`.
    have hp_exp_le : p * Real.exp (-u) ≤ (√2 + 1) * u * cx := by
      have h1 : (√2 - 1) * p ≤ u * (Real.exp u * cx) := by
        calc (√2 - 1) * p ≤ s - p := by linarith
          _ ≤ u * c := hsp
          _ ≤ u * (Real.exp u * cx) := mul_le_mul_of_nonneg_left hc_le_exp hu0
      have h2 : (√2 + 1) * ((√2 - 1) * p) = p := by
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have h3 : p ≤ (√2 + 1) * u * cx * Real.exp u := by
        have hpos : 0 ≤ √2 + 1 := by positivity
        have := mul_le_mul_of_nonneg_left h1 hpos
        linarith [show (√2 + 1) * (u * (Real.exp u * cx)) = (√2 + 1) * u * cx * Real.exp u by ring]
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (-u))
      have hexp : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      calc p * Real.exp (-u)
          ≤ (√2 + 1) * u * cx * Real.exp u * Real.exp (-u) := hmul
        _ = (√2 + 1) * u * cx * (Real.exp u * Real.exp (-u)) := by ring
        _ = (√2 + 1) * u * cx := by rw [hexp, mul_one]
    -- `sinh u ≤ u * exp u / (1 + u)` and `cosh u ≤ exp u`, so `s ≤ exp u * (p + cx * u / (1 + u))`.
    have h1u_pos : 0 < 1 + u := by linarith
    have hcosh_u : Real.cosh u ≤ Real.exp u := by
      rw [Real.cosh_eq]
      have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsinh_u : Real.sinh u ≤ Real.exp u * (u / (1 + u)) := by
      have hsu : Real.sinh u ≤ u * Real.cosh u := by
        have := sinh_add_sub_le le_rfl hu0
        simpa only [zero_add, Real.sinh_zero, sub_zero] using this
      rw [← mul_div_assoc, le_div_iff₀ h1u_pos]
      have hcs : Real.cosh u + Real.sinh u = Real.exp u := Real.cosh_add_sinh u
      nlinarith [Real.sinh_nonneg_iff.mpr hu0]
    set t := u / (1 + u)
    have ht_nn : 0 ≤ t := div_nonneg hu0 h1u_pos.le
    have hs_le : s ≤ Real.exp u * (p + cx * t) := by
      rw [hs_eq, Real.sinh_add, hsinh_x, hcosh_x]
      have h1 : p * Real.cosh u ≤ p * Real.exp u := mul_le_mul_of_nonneg_left hcosh_u hp0.le
      have h2 : cx * Real.sinh u ≤ cx * (Real.exp u * t) :=
        mul_le_mul_of_nonneg_left hsinh_u (by linarith)
      linarith
    have hBsq : B_norm ^ 2 * Real.exp (-3 * u) ≤
        16 * cx ^ 4 * Real.exp (-u) * (p + cx * t) ^ 2 := by
      have h1 : B_norm ^ 2 ≤ 16 * s ^ 2 * cx ^ 4 := by
        have hsq := pow_le_pow_left₀ hB0 hB 2
        rw [← hcx_sq] at hsq
        linarith [show (4 * s * cx ^ 2) ^ 2 = 16 * s ^ 2 * cx ^ 4 by ring]
      have hs2 : s ^ 2 ≤ Real.exp (2 * u) * (p + cx * t) ^ 2 := by
        have hsq := pow_le_pow_left₀ hs_pos.le hs_le 2
        rw [mul_pow, ← Real.exp_natCast_mul] at hsq
        simpa only [Nat.cast_ofNat] using hsq
      have h2 : B_norm ^ 2 ≤ 16 * cx ^ 4 * Real.exp (2 * u) * (p + cx * t) ^ 2 := by
        have hcx_nn : 0 ≤ cx := by linarith only [hcx_ge1]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 16))
          (pow_nonneg hcx_nn 4)
        linarith only [h1, this]
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-3 * u))
      have hexp : Real.exp (2 * u) * Real.exp (-3 * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc B_norm ^ 2 * Real.exp (-3 * u)
          ≤ 16 * cx ^ 4 * Real.exp (2 * u) * (p + cx * t) ^ 2 * Real.exp (-3 * u) := hmul
        _ = 16 * cx ^ 4 * (Real.exp (2 * u) * Real.exp (-3 * u)) * (p + cx * t) ^ 2 := by ring
        _ = 16 * cx ^ 4 * Real.exp (-u) * (p + cx * t) ^ 2 := by rw [hexp]
    -- Split `(p + cx * t)^2 = p^2 + 2 p cx t + cx^2 t^2`.
    have hcx_nn : 0 ≤ cx := by linarith only [hcx_ge1]
    have hterm1 : 16 * cx ^ 4 * Real.exp (-u) * p ^ 2 ≤ 16 * (√2 + 1) * u * p * cx ^ 5 := by
      have := mul_le_mul_of_nonneg_left hp_exp_le (show 0 ≤ 16 * cx ^ 4 * p by positivity)
      have ha : 16 * cx ^ 4 * p * (p * Real.exp (-u)) = 16 * cx ^ 4 * Real.exp (-u) * p ^ 2 := by ring
      have hb : 16 * cx ^ 4 * p * ((√2 + 1) * u * cx) = 16 * (√2 + 1) * u * p * cx ^ 5 := by ring
      linarith only [this, ha, hb]
    have hterm2 : 16 * cx ^ 4 * Real.exp (-u) * (2 * p * cx * t) ≤ 32 * u * p * cx ^ 5 := by
      have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu0])
      have ht_le_u : t ≤ u := div_le_self hu0 (by linarith only [hu0])
      have h1 : Real.exp (-u) * t ≤ u := by nlinarith only [hexp_le1, ht_le_u, ht_nn, Real.exp_pos (-u)]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * p * cx ^ 5 by positivity)
      have ha : 32 * p * cx ^ 5 * (Real.exp (-u) * t) =
          16 * cx ^ 4 * Real.exp (-u) * (2 * p * cx * t) := by ring
      linarith only [this, ha]
    have hterm3 : 16 * cx ^ 4 * Real.exp (-u) * (cx ^ 2 * t ^ 2) ≤ 128 * u * (cx ^ 6 / 54) := by
      have hexp_inv : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ h1u_pos (by linarith only [Real.add_one_le_exp u])
      have hu_cub : u / (1 + u) ^ 3 ≤ 4 / 27 := by
        rw [div_le_div_iff₀ (pow_pos h1u_pos 3) (by norm_num)]
        have hid : 4 * (1 + u) ^ 3 - 27 * u = (u + 4) * (2 * u - 1) ^ 2 := by ring
        have hnn : 0 ≤ (u + 4) * (2 * u - 1) ^ 2 :=
          mul_nonneg (by linarith only [hu0]) (sq_nonneg (2 * u - 1))
        linarith only [hid, hnn]
      have ht2_exp : Real.exp (-u) * t ^ 2 ≤ u * (4 / 27) := by
        have h1 : Real.exp (-u) * t ^ 2 ≤ (1 / (1 + u)) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_inv (sq_nonneg t)
        have h2 : (1 / (1 + u)) * t ^ 2 = u * (u / (1 + u) ^ 3) := by
          dsimp only [t]; field_simp [h1u_pos.ne']
        have h3 : u * (u / (1 + u) ^ 3) ≤ u * (4 / 27) := mul_le_mul_of_nonneg_left hu_cub hu0
        linarith only [h1, h2, h3]
      have := mul_le_mul_of_nonneg_left ht2_exp (show 0 ≤ 16 * cx ^ 6 by positivity)
      have ha : 16 * cx ^ 6 * (Real.exp (-u) * t ^ 2) =
          16 * cx ^ 4 * Real.exp (-u) * (cx ^ 2 * t ^ 2) := by ring
      have hb : 16 * cx ^ 6 * (u * (4 / 27)) = 128 * u * (cx ^ 6 / 54) := by ring
      linarith only [this, ha, hb]
    have hsum_terms : 16 * cx ^ 4 * Real.exp (-u) * (p + cx * t) ^ 2 ≤
        128 * u * (((3 + √2) / 8) * p * cx ^ 5 + cx ^ 6 / 54) := by
      have hexpand : 16 * cx ^ 4 * Real.exp (-u) * (p + cx * t) ^ 2 =
          16 * cx ^ 4 * Real.exp (-u) * p ^ 2 +
          16 * cx ^ 4 * Real.exp (-u) * (2 * p * cx * t) +
          16 * cx ^ 4 * Real.exp (-u) * (cx ^ 2 * t ^ 2) := by ring
      have hrhs : 16 * (√2 + 1) * u * p * cx ^ 5 + 32 * u * p * cx ^ 5 + 128 * u * (cx ^ 6 / 54) =
          128 * u * (((3 + √2) / 8) * p * cx ^ 5 + cx ^ 6 / 54) := by ring
      linarith only [hexpand, hterm1, hterm2, hterm3, hrhs]
    have hcoeff_710 : ((3 + √2) / 8) * cx ^ 2 ≤ 7 / 10 := by
      have hsqrt2_lt : √2 < 37 / 25 := by
        have hsq : (√2 : ℝ) ^ 2 < (37 / 25 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 2]
      have h1 : (3 + √2) / 8 * (5 / 4) ≤ 7 / 10 := by linarith only [hsqrt2_lt]
      have h2 : (3 + √2) / 8 * cx ^ 2 ≤ (3 + √2) / 8 * (5 / 4) := by
        have hpos : 0 ≤ (3 + √2) / 8 := by positivity
        nlinarith only [hpos, hcx_le]
      linarith only [h1, h2]
    have hcx6_sub : cx ^ 6 - 1 ≤ 2 * p := by
      have hcx6 : cx ^ 6 = (1 + p ^ 2) ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hcx_sq]
      rw [hcx6]
      have hdiff : 2 * p - ((1 + p ^ 2) ^ 3 - 1) = p * (2 - 3 * p - 3 * p ^ 3 - p ^ 5) := by ring
      have hp3 : p ^ 3 ≤ 1 / 8 := by nlinarith only [hp0, hp1, sq_nonneg p]
      have hp5 : p ^ 5 ≤ 1 / 32 := by
        have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith only [hp0, hp1]
        have : p ^ 5 = p ^ 3 * p ^ 2 := by ring
        nlinarith only [this, hp3, hp2, pow_nonneg hp0.le 2, pow_nonneg hp0.le 3]
      have hfac : 0 ≤ 2 - 3 * p - 3 * p ^ 3 - p ^ 5 := by linarith only [hp1, hp3, hp5]
      linarith only [hdiff, mul_nonneg hp0.le hfac]
    have hfinal_inner : ((3 + √2) / 8) * p * cx ^ 5 + cx ^ 6 / 54 ≤ p * cx ^ 3 + 1 / 54 := by
      have h1 : ((3 + √2) / 8) * p * cx ^ 5 ≤ (7 / 10) * p * cx ^ 3 := by
        have := mul_le_mul_of_nonneg_left hcoeff_710 (show 0 ≤ p * cx ^ 3 by positivity)
        have ha : p * cx ^ 3 * (((3 + √2) / 8) * cx ^ 2) = ((3 + √2) / 8) * p * cx ^ 5 := by ring
        linarith only [this, ha]
      have hcx3_ge1 : 1 ≤ cx ^ 3 := one_le_pow₀ hcx_ge1
      have h2 : (cx ^ 6 - 1) / 54 ≤ (3 / 10) * p * cx ^ 3 := by nlinarith only [hcx6_sub, hcx3_ge1, hp0]
      linarith only [h1, h2]
    calc B_norm ^ 2 * Real.exp (-3 * u)
        ≤ 16 * cx ^ 4 * Real.exp (-u) * (p + cx * t) ^ 2 := hBsq
      _ ≤ 128 * u * (((3 + √2) / 8) * p * cx ^ 5 + cx ^ 6 / 54) := hsum_terms
      _ ≤ 128 * u * (p * cx ^ 3 + 1 / 54) :=
          mul_le_mul_of_nonneg_left hfinal_inner (by positivity)

/-- Fiberwise Schwarz-Pick data `(v, w, u, r)` for the second logarithmic coefficient `B_val`
after all intermediate coefficients `j + 1, ..., 2j - 1` vanish.
Directly supplies every hypothesis of `FirstLimit.sharp_envelope` and `Estimates.fiber_comparison`. -/
theorem fiber_second_coeff_schwarz_pick {j : ℕ} (hj : 1 ≤ j)
    {P Q : ℂ[X]} (hP0 : P.coeff 0 ≠ 0)
    (hPQ_lt : ∀ i < j, P.coeff i = Q.coeff i)
    (hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖)
    {d_val B_val : ℂ}
    (hd_eq : P.coeff j - Q.coeff j = P.coeff 0 * d_val)
    (hd_ne : d_val ≠ 0)
    (hinter_zero : ∀ i, 1 ≤ i → i < j →
      P.coeff (j + i) - Q.coeff (j + i) - d_val * Q.coeff i = 0)
    (hB_eq : P.coeff (2 * j) - Q.coeff (2 * j) - d_val * Q.coeff j =
      P.coeff 0 * (B_val + d_val ^ 2 / 2)) :
    let m_y := Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖
    let s_y := Real.sinh m_y
    let c_y := Real.cosh m_y
    let p_y := ‖d_val‖ / 4
    let a_y := p_y / s_y
    let δ_y := √(1 - a_y ^ 2)
    0 < s_y ∧ 0 ≤ c_y ∧ p_y ≤ s_y ∧ c_y ^ 2 = 1 + s_y ^ 2 ∧
    ∃ v w u r : ℂ,
      ‖w‖ = a_y ∧ p_y = s_y * a_y ∧ δ_y ^ 2 = 1 - a_y ^ 2 ∧ ‖v‖ ≤ δ_y ∧
      ‖u‖ ≤ 1 - ‖v + w‖ ^ 2 ∧ ‖r‖ ≤ 1 - ‖v - w‖ ^ 2 ∧
      B_val = 2 * (s_y : ℂ) * (u - r - 4 * (c_y : ℂ) * v * w) := by
  intro m_y s_y c_y p_y a_y δ_y
  have hP_ne : P ≠ 0 := fun h0 => hP0 (by rw [h0, Polynomial.coeff_zero])
  have hQ0 : Q.coeff 0 = P.coeff 0 := (hPQ_lt 0 (by omega)).symm
  have hQ_ne : Q ≠ 0 := fun h0 => hP0 (by rw [← hQ0, h0, Polynomial.coeff_zero])
  obtain ⟨hF, hG, hhF_sum, hhG_sum, hWf, hWg, hhF0, hhG0, hhF_norm, hhG_norm, hcross, _⟩ :=
    blaschke_pair hP_ne (fun z hz => (hPQ_norm z hz).symm)
  set W := reflectPoly P
  have hW0_ne : W.eval 0 ≠ 0 := reflectPoly_eval_zero_ne_zero hP_ne
  have hW_c0 : polySeq W 0 ≠ 0 := by simpa [polySeq, Polynomial.coeff_zero_eq_eval_zero] using hW0_ne
  have hM_pos : 0 < P.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hP_ne
  have hA_pos : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr hP0
  let A0 : ℂ := P.coeff 0
  let f : ℕ → ℂ := fun n => hF n / A0
  let g : ℕ → ℂ := fun n => hG n / A0
  have hf_sum : Summable (fun n => ‖f n‖) :=
    (hhF_sum.mul_right ‖A0‖⁻¹).congr fun n => by dsimp only [f]; rw [norm_div, div_eq_mul_inv]
  have hg_sum : Summable (fun n => ‖g n‖) :=
    (hhG_sum.mul_right ‖A0‖⁻¹).congr fun n => by dsimp only [g]; rw [norm_div, div_eq_mul_inv]
  have hf0 : f 0 = 1 := by
    dsimp only [f, A0]; rw [hhF0, ← Polynomial.coeff_zero_eq_eval_zero, div_self hP0]
  have hg0 : g 0 = 1 := by
    dsimp only [g, A0]; rw [hhG0, ← Polynomial.coeff_zero_eq_eval_zero, hQ0, div_self hP0]
  set M := P.mahlerMeasure / ‖A0‖
  have hM_val_pos : 0 < M := div_pos hM_pos hA_pos
  have hf_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries f z‖ = M := fun z hz => by
    have hev : evalSeries f z = evalSeries hF z / A0 := by
      unfold evalSeries f; simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [tsum_mul_right]
    rw [hev, norm_div, hhF_norm z hz]
  have hg_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries g z‖ = M := fun z hz => by
    have hev : evalSeries g z = evalSeries hG z / A0 := by
      unfold evalSeries g; simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [tsum_mul_right]
    rw [hev, norm_div, hhG_norm z hz]
  -- Construct formal quotient `q` with `cprod g q = f - g` and `cprod (polySeq Q) q = polySeq (P - Q)`.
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
  have hQ_c0 : polySeq Q 0 ≠ 0 := by change Q.coeff 0 ≠ 0; rw [hQ0]; exact hP0
  have hq_first := cprod_first_coeff hQ_c0 hq_PQ (j := j) (fun n hn => by
    simp [polySeq, hPQ_lt n hn])
  have hq_lt : ∀ n < j, q n = 0 := hq_first.1
  have hq_j : q j = d_val := by
    have h2 := hq_first.2
    simp only [polySeq, Polynomial.coeff_sub, hQ0] at h2
    rw [hd_eq] at h2
    exact mul_left_cancel₀ hP0 h2
  have hq_mid : ∀ i, 1 ≤ i → i < j → q (j + i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi1 hij
      have hn := congrFun hq_PQ (j + i)
      simp only [cprod, polySeq, Polynomial.coeff_sub] at hn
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
      have hz := hinter_zero i hi1 hij
      have h0 : P.coeff 0 * q (j + i) = 0 := by linear_combination hn + hz
      exact (mul_eq_zero.mp h0).resolve_left hP0
  have hq_2j : q (2 * j) = B_val + d_val ^ 2 / 2 := by
    have hn := congrFun hq_PQ (2 * j)
    simp only [cprod, polySeq, Polynomial.coeff_sub] at hn
    have h0_mem : 0 ∈ Finset.range (2 * j + 1) := Finset.mem_range.mpr (by omega)
    have hj_mem : j ∈ (Finset.range (2 * j + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hj_mem] at hn
    have hrest : ∑ r ∈ ((Finset.range (2 * j + 1)).erase 0).erase j,
        Q.coeff r * q (2 * j - r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hr
      by_cases hrj : r < j
      · have hsub : 2 * j - r = j + (j - r) := by omega
        rw [hsub, hq_mid (j - r) (by omega) (by omega), mul_zero]
      · have hlt : 2 * j - r < j := by omega
        rw [hq_lt _ hlt, mul_zero]
    rw [hrest, add_zero, Nat.sub_zero, show 2 * j - j = j by omega, hQ0, hq_j] at hn
    have h0 : P.coeff 0 * q (2 * j) = P.coeff 0 * (B_val + d_val ^ 2 / 2) := by
      linear_combination hn + hB_eq
    exact mul_left_cancel₀ hP0 h0
  -- Extract `f j - g j = d_val` and `f (2 * j) - g (2 * j) = B_val + d_val ^ 2 / 2 + g j * d_val`.
  have hfg_j : f j - g j = d_val := by
    have hj_eq := congrFun hq_cprod j
    unfold cprod at hj_eq
    rw [Finset.sum_eq_single 0] at hj_eq
    · simpa only [Nat.sub_zero, hg0, one_mul, hq_j] using hj_eq.symm
    · intro r hr hr0
      have hlt : j - r < j := by have := Finset.mem_range.mp hr; omega
      rw [hq_lt _ hlt, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
  have hfg_2j : f (2 * j) - g (2 * j) = B_val + d_val ^ 2 / 2 + g j * d_val := by
    have h2j_eq := congrFun hq_cprod (2 * j)
    unfold cprod at h2j_eq
    have h0_mem : 0 ∈ Finset.range (2 * j + 1) := Finset.mem_range.mpr (by omega)
    have hj_mem : j ∈ (Finset.range (2 * j + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hj_mem] at h2j_eq
    have hrest : ∑ r ∈ ((Finset.range (2 * j + 1)).erase 0).erase j,
        g r * q (2 * j - r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hr
      by_cases hrj : r < j
      · have hsub : 2 * j - r = j + (j - r) := by omega
        rw [hsub, hq_mid (j - r) (by omega) (by omega), mul_zero]
      · have hlt : 2 * j - r < j := by omega
        rw [hq_lt _ hlt, mul_zero]
    rw [hrest, add_zero, Nat.sub_zero, show 2 * j - j = j by omega, hg0, one_mul,
      hq_2j, hq_j] at h2j_eq
    exact h2j_eq.symm
  -- Hyperbolic identities and `1 < M`.
  have hm_eq : Real.exp m_y = M := by
    dsimp only [m_y, M, A0]
    rw [Real.exp_sub, Real.exp_log hM_pos, Real.exp_log hA_pos]
  have hm_neg : Real.exp (-m_y) = 1 / M := by rw [Real.exp_neg, hm_eq, one_div]
  have hs_eq : s_y = (M - 1 / M) / 2 := by dsimp only [s_y]; rw [Real.sinh_eq, hm_eq, hm_neg]
  have hc_eq : c_y = (M + 1 / M) / 2 := by dsimp only [c_y]; rw [Real.cosh_eq, hm_eq, hm_neg]
  have hc_nn : 0 ≤ c_y := (Real.cosh_pos m_y).le
  have hc2 : c_y ^ 2 = 1 + s_y ^ 2 := by
    dsimp only [c_y, s_y]; linarith [Real.cosh_sq_sub_sinh_sq m_y]
  have hp_pos : 0 < p_y := div_pos (norm_pos_iff.mpr hd_ne) (by norm_num)
  have hf_wiener := wiener_coeff_bound hf_sum hM_val_pos (fun z hz => (hf_norm z hz).le) hj
  have hg_wiener := wiener_coeff_bound hg_sum hM_val_pos (fun z hz => (hg_norm z hz).le) hj
  rw [hf0, norm_one, one_pow] at hf_wiener
  rw [hg0, norm_one, one_pow] at hg_wiener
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
  -- Apply `schwarz_pick_second_coeff_norm` directly to `a_f = f / M` and `a_g = g / M`!
  let a_f : ℕ → ℂ := fun n => f n / (M : ℂ)
  let a_g : ℕ → ℂ := fun n => g n / (M : ℂ)
  have haf_sum : Summable (fun n => ‖a_f n‖) :=
    (hf_sum.mul_right M⁻¹).congr fun n => by
      change ‖f n‖ * M⁻¹ = ‖f n / (M : ℂ)‖
      rw [norm_div (f n) (M : ℂ), Complex.norm_real, Real.norm_of_nonneg hM_val_pos.le, div_eq_mul_inv]
  have hag_sum : Summable (fun n => ‖a_g n‖) :=
    (hg_sum.mul_right M⁻¹).congr fun n => by
      change ‖g n‖ * M⁻¹ = ‖g n / (M : ℂ)‖
      rw [norm_div (g n) (M : ℂ), Complex.norm_real, Real.norm_of_nonneg hM_val_pos.le, div_eq_mul_inv]
  have haf_bd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries a_f z‖ ≤ 1 := fun z hz => by
    have hev : evalSeries a_f z = evalSeries f z / (M : ℂ) := by
      unfold evalSeries a_f; simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [tsum_mul_right]
    rw [hev, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_val_pos.le, hf_norm z hz,
      div_self hM_val_pos.ne']
  have hag_bd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries a_g z‖ ≤ 1 := fun z hz => by
    have hev : evalSeries a_g z = evalSeries g z / (M : ℂ) := by
      unfold evalSeries a_g; simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [tsum_mul_right]
    rw [hev, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_val_pos.le, hg_norm z hz,
      div_self hM_val_pos.ne']
  set r0 : ℝ := 1 / M
  have hr0_pos : 0 < r0 := one_div_pos.mpr hM_val_pos
  have hr0_lt1 : r0 < 1 := (div_lt_one hM_val_pos).mpr hM_gt1
  have haf0 : a_f 0 = (r0 : ℂ) := by dsimp only [a_f, r0]; rw [hf0]; push_cast; rfl
  have hag0 : a_g 0 = (r0 : ℂ) := by dsimp only [a_g, r0]; rw [hg0]; push_cast; rfl
  have hsp_f := schwarz_pick_second_coeff_norm haf_sum haf_bd hr0_pos hr0_lt1 haf0 hj
  have hsp_g := schwarz_pick_second_coeff_norm hag_sum hag_bd hr0_pos hr0_lt1 hag0 hj
  set d0 : ℝ := 1 - r0 ^ 2
  set ϕ₁ : ℂ := a_f j / (d0 : ℂ)
  set ϕ₂ : ℂ := (a_f (2 * j) + (r0 : ℂ) * a_f j ^ 2 / (d0 : ℂ)) / (d0 : ℂ)
  set ψ₁ : ℂ := a_g j / (d0 : ℂ)
  set ψ₂ : ℂ := (a_g (2 * j) + (r0 : ℂ) * a_g j ^ 2 / (d0 : ℂ)) / (d0 : ℂ)
  have hd0_eq : (d0 : ℂ) = (2 * s_y : ℂ) / (M : ℂ) := by
    have h1 : d0 = 2 * s_y / M := by
      rw [hs_eq]; dsimp only [d0, r0]; field_simp [hM_val_pos.ne']
    exact_mod_cast h1
  have hMC_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_val_pos.ne'
  have h2sC_ne : (2 * s_y : ℂ) ≠ 0 := by
    rw [show (2 * s_y : ℂ) = ((2 * s_y : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_ne_zero]
    linarith
  have hd0C_ne : (d0 : ℂ) ≠ 0 := by rw [hd0_eq]; exact div_ne_zero h2sC_ne hMC_ne
  -- Simplify `f j = 2 s ϕ₁`, `g j = 2 s ψ₁`, `f (2 j)`, `g (2 j)`.
  have hfj_eq : f j = (2 * s_y : ℂ) * ϕ₁ := by
    dsimp only [ϕ₁, a_f]; rw [hd0_eq]; field_simp [hMC_ne, h2sC_ne]
  have hgj_eq : g j = (2 * s_y : ℂ) * ψ₁ := by
    dsimp only [ψ₁, a_g]; rw [hd0_eq]; field_simp [hMC_ne, h2sC_ne]
  have h1M_cs : (1 / M : ℂ) = (c_y : ℂ) - (s_y : ℂ) := by
    have : 1 / M = c_y - s_y := by rw [hc_eq, hs_eq]; ring
    exact_mod_cast this
  have hf2j_eq : f (2 * j) = (2 * s_y : ℂ) * ϕ₂ - (2 * s_y : ℂ) * ((c_y : ℂ) - (s_y : ℂ)) * ϕ₁ ^ 2 := by
    have h1 : a_f (2 * j) = (d0 : ℂ) * ϕ₂ - (r0 : ℂ) * (d0 : ℂ) * ϕ₁ ^ 2 := by
      dsimp only [ϕ₂, ϕ₁]; field_simp [hd0C_ne]; ring
    have h2 : f (2 * j) = (M : ℂ) * a_f (2 * j) := by dsimp only [a_f]; field_simp [hMC_ne]
    rw [h2, h1, hd0_eq, show (r0 : ℂ) = (1 / M : ℂ) by dsimp only [r0]; push_cast; rfl, h1M_cs]
    field_simp [hMC_ne]
  have hg2j_eq : g (2 * j) = (2 * s_y : ℂ) * ψ₂ - (2 * s_y : ℂ) * ((c_y : ℂ) - (s_y : ℂ)) * ψ₁ ^ 2 := by
    have h1 : a_g (2 * j) = (d0 : ℂ) * ψ₂ - (r0 : ℂ) * (d0 : ℂ) * ψ₁ ^ 2 := by
      dsimp only [ψ₂, ψ₁]; field_simp [hd0C_ne]; ring
    have h2 : g (2 * j) = (M : ℂ) * a_g (2 * j) := by dsimp only [a_g]; field_simp [hMC_ne]
    rw [h2, h1, hd0_eq, show (r0 : ℂ) = (1 / M : ℂ) by dsimp only [r0]; push_cast; rfl, h1M_cs]
    field_simp [hMC_ne]
  -- Define `v = (ϕ₁ + ψ₁) / 2`, `w = (ϕ₁ - ψ₁) / 2`, `u = ϕ₂`, `r = ψ₂`.
  let v : ℂ := (ϕ₁ + ψ₁) / 2
  let w : ℂ := (ϕ₁ - ψ₁) / 2
  have hvw_add : v + w = ϕ₁ := by dsimp only [v, w]; ring
  have hvw_sub : v - w = ψ₁ := by dsimp only [v, w]; ring
  have hd_4sw : d_val = 4 * (s_y : ℂ) * w := by
    rw [← hfg_j, hfj_eq, hgj_eq, ← hvw_add, ← hvw_sub]; ring
  have hw_norm : ‖w‖ = a_y := by
    have h1 := congrArg norm hd_4sw
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le] at h1
    dsimp only [a_y, p_y]
    field_simp [hs_pos.ne']
    linarith
  have hp_eq_sa : p_y = s_y * a_y := by dsimp only [a_y]; field_simp [hs_pos.ne']
  have ha_le1 : a_y ≤ 1 := (div_le_one hs_pos).mpr hp_le_s
  have hδ_sq : δ_y ^ 2 = 1 - a_y ^ 2 := Real.sq_sqrt (by nlinarith [div_nonneg hp_pos.le hs_pos.le])
  have hv_le_δ : ‖v‖ ≤ δ_y := by
    have hpara : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]; ring
    have h1 : ‖v + w‖ ^ 2 ≤ 1 := by rw [hvw_add]; nlinarith [hsp_f.1, norm_nonneg ϕ₁]
    have h2 : ‖v - w‖ ^ 2 ≤ 1 := by rw [hvw_sub]; nlinarith [hsp_g.1, norm_nonneg ψ₁]
    have hv2 : ‖v‖ ^ 2 ≤ δ_y ^ 2 := by rw [hδ_sq, ← hw_norm]; linarith
    nlinarith [norm_nonneg v, Real.sqrt_nonneg (1 - a_y ^ 2)]
  have hB_formula : B_val = 2 * (s_y : ℂ) * (ϕ₂ - ψ₂ - 4 * (c_y : ℂ) * v * w) := by
    have h1 : B_val = f (2 * j) - g (2 * j) - g j * d_val - d_val ^ 2 / 2 := by
      linear_combination -hfg_2j
    rw [h1, hf2j_eq, hg2j_eq, hgj_eq, hd_4sw, ← hvw_add, ← hvw_sub]
    ring
  refine ⟨hs_pos, hc_nn, hp_le_s, hc2, v, w, ϕ₂, ψ₂, hw_norm, hp_eq_sa, hδ_sq, hv_le_δ, ?_, ?_, hB_formula⟩
  · rw [hvw_add]; exact hsp_f.2
  · rw [hvw_sub]; exact hsp_g.2

/-- **Draft 27 Lemma `le:sharp`** (`first_limit_second.tex`, eq:soft):
At any fiber with `0 < ‖d_val‖ / 4 ≤ 1 / 2` and vanished intermediate coefficients,
`‖B_val‖ ^ 2 * exp (-3 * u_y) ≤ 128 * u_y * (p_y * c_x ^ 3 + 1 / 54)`. -/
theorem fiber_second_coeff_soft_bound {j : ℕ} (hj : 1 ≤ j)
    {P Q : ℂ[X]} (hP0 : P.coeff 0 ≠ 0)
    (hPQ_lt : ∀ i < j, P.coeff i = Q.coeff i)
    (hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖)
    {d_val B_val : ℂ}
    (hd_eq : P.coeff j - Q.coeff j = P.coeff 0 * d_val)
    (hd_ne : d_val ≠ 0)
    (hd_le : ‖d_val‖ / 4 ≤ 1 / 2)
    (hinter_zero : ∀ i, 1 ≤ i → i < j →
      P.coeff (j + i) - Q.coeff (j + i) - d_val * Q.coeff i = 0)
    (hB_eq : P.coeff (2 * j) - Q.coeff (2 * j) - d_val * Q.coeff j =
      P.coeff 0 * (B_val + d_val ^ 2 / 2)) :
    let m_y := Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖
    let p_y := ‖d_val‖ / 4
    let u_y := m_y - Real.arsinh p_y
    ‖B_val‖ ^ 2 * Real.exp (-3 * u_y) ≤ 128 * u_y * (p_y * (√(1 + p_y ^ 2)) ^ 3 + 1 / 54) := by
  intro m_y p_y u_y
  obtain ⟨hs_pos, hc_nn, hp_le_s, hc2, v, w, u, r, hw, hp, hδ, hv, hu, hr, hB⟩ :=
    fiber_second_coeff_schwarz_pick hj hP0 hPQ_lt hPQ_norm hd_eq hd_ne hinter_zero hB_eq
  have hp_pos : 0 < p_y := div_pos (norm_pos_iff.mpr hd_ne) (by norm_num)
  have hu_nn : 0 ≤ u_y := by
    dsimp only [u_y]
    have h1 : Real.arsinh p_y ≤ m_y := by
      rw [← Real.arsinh_sinh m_y]
      exact Real.arsinh_strictMono.monotone hp_le_s
    linarith
  have hxm : Real.arsinh p_y + u_y = m_y := by dsimp only [u_y]; ring
  have henv := sharp_envelope (Real.sinh m_y) (Real.cosh m_y) p_y (p_y / Real.sinh m_y)
    (√(1 - (p_y / Real.sinh m_y) ^ 2)) v w u r B_val
    hs_pos.le hc_nn hw hp hδ hv hc2 hu hr hB
  exact soft_bound_of_envelope hp_pos hd_le hu_nn (by rw [hxm]) (by rw [hxm]) (norm_nonneg B_val)
    henv.1 henv.2

end FirstLimit
