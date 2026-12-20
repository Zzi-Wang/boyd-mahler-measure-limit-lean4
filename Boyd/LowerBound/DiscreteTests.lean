module

public import Boyd.LowerBound.SecondCoefficient

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23 ComplexConjugate
open Real Complex MeasureTheory Filter Topology UnitAddTorus Polynomial Manuscript.D23 Manuscript.D26

namespace FirstLimit

private def idx1Hom : ℤ →+ Index 1 where
  toFun k := idx1 k
  map_zero' := (idx1_eq_zero_iff 0).mpr rfl
  map_add' a b := by apply ofLex.injective; ext i; fin_cases i; rfl

private lemma ofLex_idx1 (a : ℤ) : ofLex (idx1 a) 0 = a := rfl

private lemma polyToLaurent1_coeff_neg (P : ℤ[X]) (k : ℤ) (hk : k < 0) :
    (polyToLaurent1 P).coeff (idx1 k) = 0 := by
  unfold polyToLaurent1
  rw [laurent_coeff_finset_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine ite_eq_right fun heq => ?_
  have h0 := congrFun (congrArg ofLex heq) 0
  rw [ofLex_idx1, ofLex_idx1] at h0
  omega

/-!
# Discrete Coefficient Test and Opposite Signs (`first_limit_second.tex` Sections 5.1 & 5.2)

Proves:
1. `discrete_three_step_elim`: the purely finite 3-step coefficient elimination showing that
   if `β 0 = 1`, `‖β - 1‖_2 < 0.2`, `qZ` is even off `{N, N + 2k}` and odd at `{N, N + 2k}`,
   and `‖β * (1 - ε_X X^k / 5) * (qZ / 2)‖_2^2 < 0.85`, then `qZ` is supported solely on
   `{N, N + 2k}` with values `±1`.
2. `discrete_test_1d`: the 1-variable discrete test using the continuous regularized weight
   `w = (3/2) Φ_δ - (1/2) Ψ_ε - (3/2) x` with `Manuscript.D23.stage`, `fiber_second_coeff_soft_bound`,
   and `FirstLimit.{weight_poly_lt_49, cosh_cube_le, energy_const_lt_85}`.
3. `discrete_test_multivar`: the multivariate lift via Kronecker specialization keeping `t`
   independent and upper semicontinuity of `logMeasure` via `+ δ` regularization + equidistribution.
4. `second_coeff_structure`: excludes equal signs via `FirstLimit.cosine_branch_sum_gt`, proving
   `2 * (F_{2j} - G_{2j} - d * G_j) = (d^2 + ε * b_1^2 - ε * b_2^2) * A` with `|ε| = 1`.
-/

/-! ### 1. Finite Euclidean Norm Helpers and 3-Step Coefficient Elimination -/

/-- Reverse triangle inequality for finite `ℓ²` norms on a `Finset ℕ`. -/
private lemma sqrt_sum_sq_sub_le (S : Finset ℕ) (x y : ℕ → ℂ) :
    √(∑ n ∈ S, ‖x n‖ ^ 2) - √(∑ n ∈ S, ‖y n‖ ^ 2) ≤ √(∑ n ∈ S, ‖x n + y n‖ ^ 2) := by
  -- Equivalent to `√(∑ ‖(x + y) - y‖^2) ≤ √(∑ ‖x + y‖^2) + √(∑ ‖y‖^2)`.
  set A := √(∑ n ∈ S, ‖x n + y n‖ ^ 2)
  set B := √(∑ n ∈ S, ‖y n‖ ^ 2)
  have hAnn : 0 ≤ A := Real.sqrt_nonneg _
  have hBnn : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑ n ∈ S, ‖x n + y n‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBsq : B ^ 2 = ∑ n ∈ S, ‖y n‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  suffices htri : √(∑ n ∈ S, ‖x n‖ ^ 2) ≤ A + B by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  have hcs : ∑ n ∈ S, ‖x n + y n‖ * ‖y n‖ ≤ A * B := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖x n + y n‖) (fun n => ‖y n‖)
    rw [← hAsq, ← hBsq, ← mul_pow] at hsq
    nlinarith [Finset.sum_nonneg (s := S) (f := fun n => ‖x n + y n‖ * ‖y n‖) (fun _ _ => by positivity),
      mul_nonneg hAnn hBnn]
  have hpt : ∀ n ∈ S, ‖x n‖ ^ 2 ≤ ‖x n + y n‖ ^ 2 + 2 * (‖x n + y n‖ * ‖y n‖) + ‖y n‖ ^ 2 := by
    intro n _
    have h1 : ‖x n‖ ≤ ‖x n + y n‖ + ‖y n‖ := by
      have := norm_sub_le (x n + y n) (y n)
      simpa only [add_sub_cancel_right] using this
    have h2 : ‖x n‖ ^ 2 ≤ (‖x n + y n‖ + ‖y n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖x n + y n‖ + ‖y n‖) ^ 2 = ‖x n + y n‖ ^ 2 + 2 * (‖x n + y n‖ * ‖y n‖) + ‖y n‖ ^ 2 by ring]
  calc ∑ n ∈ S, ‖x n‖ ^ 2
      ≤ ∑ n ∈ S, (‖x n + y n‖ ^ 2 + 2 * (‖x n + y n‖ * ‖y n‖) + ‖y n‖ ^ 2) :=
        Finset.sum_le_sum hpt
    _ = (∑ n ∈ S, ‖x n + y n‖ ^ 2) + 2 * (∑ n ∈ S, ‖x n + y n‖ * ‖y n‖) + ∑ n ∈ S, ‖y n‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A ^ 2 + 2 * (A * B) + B ^ 2 := by rw [← hAsq, ← hBsq]; linarith
    _ = (A + B) ^ 2 := by ring

/-- Triangle inequality for finite `ℓ²` norms on a `Finset ℕ`. -/
private lemma sqrt_sum_sq_add_le (S : Finset ℕ) (x y : ℕ → ℂ) :
    √(∑ n ∈ S, ‖x n + y n‖ ^ 2) ≤ √(∑ n ∈ S, ‖x n‖ ^ 2) + √(∑ n ∈ S, ‖y n‖ ^ 2) := by
  have h := sqrt_sum_sq_sub_le S (fun n => x n + y n) (fun n => -y n)
  have h1 : ∀ n, x n + y n + -y n = x n := fun n => by ring
  simp_rw [h1, norm_neg] at h
  linarith

/-- Purely finite 3-step coefficient elimination (`first_limit_second.tex` lines 83–90). -/
theorem discrete_three_step_elim {k N : ℕ} (hk : 1 ≤ k) {ε_X : ℤ} (hε_X : |ε_X| = 1)
    {β : ℕ → ℂ} (hβ0 : β 0 = 1)
    (hβ_sq : Summable (fun n => ‖β (n + 1)‖ ^ 2))
    (hβ_norm : (∑' n, ‖β (n + 1)‖ ^ 2) < 4 / 100)
    {qZ : ℕ → ℤ}
    (heven : ∀ n, n ≠ N → n ≠ N + 2 * k → Even (qZ n))
    (hodd1 : Odd (qZ N))
    (hodd2 : Odd (qZ (N + 2 * k)))
    (hR_bound : ∀ T : Finset ℕ,
      let W : ℕ → ℂ := fun n => (if n = 0 then (1 : ℂ) else 0) - (if n = k then ((ε_X : ℂ) / 5) else 0)
      ∑ n ∈ T, ‖cprod (cprod β W) (fun n => (qZ n : ℂ) / 2) n‖ ^ 2 < 85 / 100) :
    ∃ ε η : ℤ, |ε| = 1 ∧ |η| = 1 ∧
      ∀ n : ℕ, qZ n = (if n = N then ε else 0) + (if n = N + 2 * k then η else 0) := by
  let W : ℕ → ℂ := fun n => (if n = 0 then (1 : ℂ) else 0) - (if n = k then ((ε_X : ℂ) / 5) else 0)
  let Q : ℕ → ℂ := fun n => (qZ n : ℂ) / 2
  let BW : ℕ → ℂ := cprod β W
  let R : ℕ → ℂ := cprod BW Q
  have hR_le : ∀ T : Finset ℕ, ∑ n ∈ T, ‖R n‖ ^ 2 < 85 / 100 := fun T => hR_bound T
  have hε_norm : ‖(ε_X : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hε_X
  have hβ_lt : ∀ r : ℕ, 1 ≤ r → ‖β r‖ < 1 / 5 := by
    intro r hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hsq : ‖β (r' + 1)‖ ^ 2 < (1 / 5 : ℝ) ^ 2 := by
      have hle := hβ_sq.le_tsum r' fun _ _ => sq_nonneg _
      linarith
    nlinarith [norm_nonneg (β (r' + 1))]
  have hW0 : W 0 = 1 := by simp [W, show (0 : ℕ) ≠ k by omega]
  have hBW_eq : ∀ n : ℕ, BW n = β n - (if k ≤ n then ((ε_X : ℂ) / 5) * β (n - k) else 0) := by
    intro n
    dsimp only [BW, cprod]
    have hcomm : ∑ i ∈ Finset.range (n + 1), β i * W (n - i) =
        ∑ i ∈ Finset.range (n + 1), W i * β (n - i) := by
      simpa only [cprod] using congrFun (cprod_comm β W) n
    rw [hcomm]
    have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn]
      have hk_mem : k ∈ (Finset.range (n + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hk_mem]
      have hrest : ∑ i ∈ ((Finset.range (n + 1)).erase 0).erase k, W i * β (n - i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp only [Finset.mem_erase, Finset.mem_range] at hi
          simp [W, hi.1, hi.2.1]
      rw [hrest, add_zero, Nat.sub_zero, hW0, one_mul]
      have hWk : W k = -((ε_X : ℂ) / 5) := by simp [W, show k ≠ 0 by omega]
      rw [hWk]; ring
    · rw [ite_eq_right hkn]
      rw [Finset.sum_eq_single 0]
      · simp [hW0]
      · intro i hi hi0
        have hilt : i < k := by have := Finset.mem_range.mp hi; omega
        simp [W, hi0, show i ≠ k by omega]
      · intro h; exact absurd h0_mem h
  have hBW0 : BW 0 = 1 := by
    rw [hBW_eq 0, ite_eq_right (by omega : ¬ k ≤ 0), sub_zero, hβ0]
  have hBW_lt : ∀ r : ℕ, 1 ≤ r → ‖BW r‖ < 2 / 5 := by
    intro r hr
    rw [hBW_eq r]
    by_cases hkr : k ≤ r
    · rw [ite_eq_left hkr]
      have h1 : ‖β r - ((ε_X : ℂ) / 5) * β (r - k)‖ ≤ ‖β r‖ + (1 / 5) * ‖β (r - k)‖ := by
        calc ‖β r - ((ε_X : ℂ) / 5) * β (r - k)‖
            ≤ ‖β r‖ + ‖((ε_X : ℂ) / 5) * β (r - k)‖ := norm_sub_le _ _
          _ = ‖β r‖ + (1 / 5) * ‖β (r - k)‖ := by
              rw [norm_mul, norm_div, hε_norm, Complex.norm_ofNat]
      by_cases heq : r = k
      · have h0 : r - k = 0 := by omega
        rw [h0, hβ0, norm_one] at h1
        rw [h0, hβ0]
        linarith [hβ_lt r hr]
      · have hpos : 1 ≤ r - k := by omega
        linarith [hβ_lt r hr, hβ_lt (r - k) hpos]
    · rw [ite_eq_right hkr, sub_zero]
      linarith [hβ_lt r hr]
  -- Step 1: `qZ n = 0` for all `n < N`, and `|qZ N| = 1`.
  have hstep1_lt : ∀ n < N, qZ n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      by_contra hne
      have hRn : R n = Q n := by
        dsimp only [R, cprod]
        rw [Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, hBW0, one_mul]
        · intro r hr hr0
          have hlt : n - r < n := by have := Finset.mem_range.mp hr; omega
          have hz : qZ (n - r) = 0 := ih (n - r) hlt (lt_trans hlt hnN)
          simp [Q, hz]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
      have hev := heven n (by omega) (by omega)
      obtain ⟨m, hm⟩ := hev
      have hm_ne : m ≠ 0 := by intro h0; apply hne; rw [hm, h0, add_zero]
      have hQn_ge1 : (1 : ℝ) ≤ ‖Q n‖ := by
        dsimp only [Q]
        have hq : (qZ n : ℂ) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
        rw [hq, Complex.norm_intCast]
        have habs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
        exact_mod_cast habs
      have hbd := hR_le {n}
      rw [Finset.sum_singleton, hRn] at hbd
      nlinarith
  have hRN_eq : R N = Q N := by
    dsimp only [R, cprod]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, hBW0, one_mul]
    · intro r hr hr0
      have hlt : N - r < N := by have := Finset.mem_range.mp hr; omega
      simp [Q, hstep1_lt (N - r) hlt]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h
  have hqN_abs : |qZ N| = 1 := by
    have hbd := hR_le {N}
    rw [Finset.sum_singleton, hRN_eq] at hbd
    dsimp only [Q] at hbd
    rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat] at hbd
    have hlt2 : (|(qZ N : ℝ)|) < 2 := by nlinarith [abs_nonneg (qZ N : ℝ)]
    have hlt2Z : |qZ N| < 2 := by exact_mod_cast hlt2
    obtain ⟨m, hm⟩ := hodd1
    have hne0 : qZ N ≠ 0 := by omega
    have hge1 : 1 ≤ |qZ N| := Int.one_le_abs hne0
    omega
  have hQN_norm : ‖Q N‖ = 1 / 2 := by
    dsimp only [Q]
    rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat]
    have h1 : |(qZ N : ℝ)| = 1 := by exact_mod_cast hqN_abs
    rw [h1]
  -- Step 2: `qZ n = 0` for `N < n < N + 2 * k`, and `|qZ (N + 2 * k)| = 1`.
  have hstep2_mid : ∀ n, N < n → n < N + 2 * k → qZ n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hNn hn2k
      by_contra hne
      have hRn : R n = Q n + BW (n - N) * Q N := by
        dsimp only [R, cprod]
        have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
        have hr_mem : n - N ∈ (Finset.range (n + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hr_mem]
        have hrest : ∑ r ∈ ((Finset.range (n + 1)).erase 0).erase (n - N), BW r * Q (n - r) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_range] at hr
            by_cases hlt : n - r < N
            · simp [Q, hstep1_lt (n - r) hlt]
            · have hmid : N < n - r ∧ n - r < n := by omega
              simp [Q, ih (n - r) hmid.2 hmid.1 (by omega)]
        rw [hrest, add_zero, Nat.sub_zero, hBW0, one_mul, show n - (n - N) = N by omega]
      obtain ⟨m, hm⟩ := heven n (by omega) (by omega)
      have hm_ne : m ≠ 0 := by intro h0; apply hne; rw [hm, h0, add_zero]
      have hQn_ge1 : (1 : ℝ) ≤ ‖Q n‖ := by
        dsimp only [Q]
        have hq : (qZ n : ℂ) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
        rw [hq, Complex.norm_intCast]
        exact_mod_cast (Int.one_le_abs hm_ne)
      have hcross_lt : ‖BW (n - N) * Q N‖ < 1 / 5 := by
        rw [norm_mul, hQN_norm]
        linarith [hBW_lt (n - N) (by omega)]
      have hRn_gt : (4 / 5 : ℝ) < ‖R n‖ := by
        rw [hRn]
        have h1 := norm_sub_norm_le (Q n) (-(BW (n - N) * Q N))
        rw [sub_neg_eq_add, norm_neg] at h1
        linarith
      have hbd := hR_le {N, n}
      rw [Finset.sum_pair (by omega : N ≠ n), hRN_eq, hQN_norm] at hbd
      nlinarith
  have hq2k_abs : |qZ (N + 2 * k)| = 1 := by
    have hR2k : R (N + 2 * k) = Q (N + 2 * k) + BW (2 * k) * Q N := by
      dsimp only [R, cprod]
      have h0_mem : 0 ∈ Finset.range (N + 2 * k + 1) := Finset.mem_range.mpr (by omega)
      have hr_mem : 2 * k ∈ (Finset.range (N + 2 * k + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hr_mem]
      have hrest : ∑ r ∈ ((Finset.range (N + 2 * k + 1)).erase 0).erase (2 * k),
          BW r * Q (N + 2 * k - r) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          simp only [Finset.mem_erase, Finset.mem_range] at hr
          by_cases hlt : N + 2 * k - r < N
          · simp [Q, hstep1_lt _ hlt]
          · simp [Q, hstep2_mid (N + 2 * k - r) (by omega) (by omega)]
      rw [hrest, add_zero, Nat.sub_zero, hBW0, one_mul, Nat.add_sub_cancel]
    have hcross_lt : ‖BW (2 * k) * Q N‖ < 1 / 5 := by
      rw [norm_mul, hQN_norm]
      linarith [hBW_lt (2 * k) (by omega)]
    have hbd := hR_le {N, N + 2 * k}
    rw [Finset.sum_pair (by omega : N ≠ N + 2 * k), hRN_eq, hQN_norm] at hbd
    have hR2k_lt : ‖R (N + 2 * k)‖ < 4 / 5 := by
      have : ‖R (N + 2 * k)‖ ^ 2 < (4 / 5 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg (R (N + 2 * k))]
    have hQ2k_lt : ‖Q (N + 2 * k)‖ < 1 := by
      rw [hR2k] at hR2k_lt
      have h1 := norm_sub_norm_le (Q (N + 2 * k)) (-(BW (2 * k) * Q N))
      rw [sub_neg_eq_add, norm_neg] at h1
      linarith
    dsimp only [Q] at hQ2k_lt
    rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat] at hQ2k_lt
    have hlt2Z : |qZ (N + 2 * k)| < 2 := by exact_mod_cast (show |(qZ (N + 2 * k) : ℝ)| < 2 by linarith)
    obtain ⟨m, hm⟩ := hodd2
    have hne0 : qZ (N + 2 * k) ≠ 0 := by omega
    have hge1 : 1 ≤ |qZ (N + 2 * k)| := Int.one_le_abs hne0
    omega
  have hQ2k_norm : ‖Q (N + 2 * k)‖ = 1 / 2 := by
    dsimp only [Q]
    rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat]
    have h1 : |(qZ (N + 2 * k) : ℝ)| = 1 := by exact_mod_cast hq2k_abs
    rw [h1]
  -- Step 3: `qZ n = 0` for all `n > N + 2 * k`.
  have hstep3_gt : ∀ n, N + 2 * k < n → qZ n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind l ih =>
      intro hl_gt
      by_contra hne
      let S_idx : Finset ℕ := Finset.Icc (N + 1) l
      let β' : ℕ → ℂ := fun n => if n = 0 then 0 else β n
      let WQ : ℕ → ℂ := cprod W Q
      let Q0 : ℕ → ℂ := fun n => (if n = N then Q N else 0) + (if n = N + 2 * k then Q (N + 2 * k) else 0)
      let WQ0 : ℕ → ℂ := cprod W Q0
      -- Express `R n = WQ n + cprod β' WQ0 n` for all `n ≤ l`.
      have hQ_eq_Q0 : ∀ m < l, Q m = Q0 m := fun m hm => by
        dsimp only [Q0]
        by_cases h1 : m = N
        · rw [h1, ite_eq_left rfl, ite_eq_right (by omega : N ≠ N + 2 * k), add_zero]
        · by_cases h2 : m = N + 2 * k
          · rw [h2, ite_eq_right (by omega : N + 2 * k ≠ N), ite_eq_left rfl, zero_add]
          · have hz : qZ m = 0 := by
              by_cases hlt : m < N
              · exact hstep1_lt m hlt
              · by_cases hmid : m < N + 2 * k
                · exact hstep2_mid m (by omega) hmid
                · exact ih m hm (by omega)
            simp [Q, hz, h1, h2]
      have hWQ_eq_WQ0 : ∀ m < l, WQ m = WQ0 m := fun m hm => by
        dsimp only [WQ, WQ0, cprod]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : m - i < l := by have := Finset.mem_range.mp hi; omega
        rw [hQ_eq_Q0 (m - i) hlt]
      have hR_split : ∀ n ≤ l, R n = WQ n + cprod β' WQ0 n := fun n hn => by
        have hassoc : R n = cprod β WQ n := by
          dsimp only [R, BW, WQ]; rw [cprod_assoc]
        rw [hassoc]
        dsimp only [cprod]
        have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
        rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
        have hβ'0 : β' 0 = 0 := by simp [β']
        rw [Nat.sub_zero, hβ0, one_mul, hβ'0, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        have hi0 : i ≠ 0 := hi.1
        have hlt : n - i < l := by omega
        rw [show β' i = β i by simp [β', hi0], hWQ_eq_WQ0 (n - i) hlt]
      -- Compute `WQ n` explicitly for any `n`: `WQ n = Q n - (if k ≤ n then (ε_X / 5) * Q (n - k) else 0)`.
      have hWQ_formula : ∀ (g : ℕ → ℂ) (n : ℕ),
          cprod W g n = g n - (if k ≤ n then ((ε_X : ℂ) / 5) * g (n - k) else 0) := fun g n => by
        dsimp only [cprod]
        have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
        by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn]
          have hk_mem : k ∈ (Finset.range (n + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hk_mem]
          have hrest : ∑ i ∈ ((Finset.range (n + 1)).erase 0).erase k, W i * g (n - i) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              simp only [Finset.mem_erase, Finset.mem_range] at hi
              simp [W, hi.1, hi.2.1]
          rw [hrest, add_zero, Nat.sub_zero, hW0, one_mul]
          have hWk : W k = -((ε_X : ℂ) / 5) := by simp [W, show k ≠ 0 by omega]
          rw [hWk]; ring
        · rw [ite_eq_right hkn, Finset.sum_eq_single 0]
          · simp [hW0]
          · intro i hi hi0
            have hilt : i < k := by have := Finset.mem_range.mp hi; omega
            simp [W, hi0, show i ≠ k by omega]
          · intro h; exact absurd h0_mem h
      -- Lower bound on `∑ n ∈ S_idx, ‖WQ n‖^2`: check `{N + k, N + 2*k, l} ⊆ S_idx`.
      have hWQ_lower : (107 : ℝ) / 100 ≤ ∑ n ∈ S_idx, ‖WQ n‖ ^ 2 := by
        have hsub : ({N + k, N + 2 * k, l} : Finset ℕ) ⊆ S_idx := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [S_idx, Finset.mem_Icc]
          rcases hx with rfl | rfl | rfl <;> omega
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => ‖WQ n‖ ^ 2) hsub fun _ _ _ => sq_nonneg _
        rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : N + 2 * k ≠ l)] at hle
        have h1 : ‖WQ (N + k)‖ = 1 / 10 := by
          rw [show WQ (N + k) = cprod W Q (N + k) from rfl, hWQ_formula Q (N + k),
            ite_eq_left (by omega : k ≤ N + k), Nat.add_sub_cancel]
          have hz : Q (N + k) = 0 := by simp [Q, hstep2_mid (N + k) (by omega) (by omega)]
          rw [hz, zero_sub, norm_neg, norm_mul, norm_div, hε_norm, Complex.norm_ofNat, hQN_norm]
          norm_num
        have h2 : ‖WQ (N + 2 * k)‖ = 1 / 2 := by
          rw [show WQ (N + 2 * k) = cprod W Q (N + 2 * k) from rfl, hWQ_formula Q (N + 2 * k),
            ite_eq_left (by omega : k ≤ N + 2 * k), show N + 2 * k - k = N + k by omega]
          have hz : Q (N + k) = 0 := by simp [Q, hstep2_mid (N + k) (by omega) (by omega)]
          rw [hz, mul_zero, sub_zero, hQ2k_norm]
        have h3 : (9 / 10 : ℝ) ≤ ‖WQ l‖ := by
          rw [show WQ l = cprod W Q l from rfl, hWQ_formula Q l,
            ite_eq_left (by omega : k ≤ l)]
          obtain ⟨m, hm⟩ := heven l (by omega) (by omega)
          have hm_ne : m ≠ 0 := by intro h0; apply hne; rw [hm, h0, add_zero]
          have hQl_ge1 : (1 : ℝ) ≤ ‖Q l‖ := by
            dsimp only [Q]
            have hq : (qZ l : ℂ) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
            rw [hq, Complex.norm_intCast]
            exact_mod_cast (Int.one_le_abs hm_ne)
          have hQlk_le : ‖Q (l - k)‖ ≤ 1 / 2 := by
            by_cases heq : l - k = N + 2 * k
            · rw [heq, hQ2k_norm]
            · have hz : qZ (l - k) = 0 := by
                by_cases hlt : l - k < N + 2 * k
                · exact hstep2_mid (l - k) (by omega) hlt
                · exact ih (l - k) (by omega) (by omega)
              simp [Q, hz]
          have hsub_le := norm_sub_norm_le (Q l) (((ε_X : ℂ) / 5) * Q (l - k))
          have hterm : ‖((ε_X : ℂ) / 5) * Q (l - k)‖ ≤ 1 / 10 := by
            rw [norm_mul, norm_div, hε_norm, Complex.norm_ofNat]
            linarith
          linarith
        have h3sq : (81 : ℝ) / 100 ≤ ‖WQ l‖ ^ 2 := by nlinarith
        rw [h1, h2] at hle
        linarith
      -- Upper bound on `√(∑ n ∈ S_idx, ‖cprod β' WQ0 n‖^2) ≤ 6 / 25 (= 0.24)`.
      have hshift_bound : ∀ (m : ℕ) (c : ℂ),
          √(∑ n ∈ S_idx, ‖(if m ≤ n then c * β' (n - m) else 0)‖ ^ 2) ≤ ‖c‖ * (1 / 5) := by
        intro m c
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [mul_pow]
        let S_m := S_idx.filter (fun n => m ≤ n)
        have hsum_eq : ∑ n ∈ S_idx, ‖(if m ≤ n then c * β' (n - m) else 0)‖ ^ 2 =
            ‖c‖ ^ 2 * ∑ n ∈ S_m, ‖β' (n - m)‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · rw [norm_mul, mul_pow]
          · simp
        rw [hsum_eq]
        have hβ'_sum : ∑ n ∈ S_m, ‖β' (n - m)‖ ^ 2 ≤ 4 / 100 := by
          let S_pos := S_m.filter (fun n => m < n)
          have hfilt : ∑ n ∈ S_m, ‖β' (n - m)‖ ^ 2 = ∑ n ∈ S_pos, ‖β (n - m)‖ ^ 2 := by
            dsimp only [S_pos]
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hle : m ≤ n := (Finset.mem_filter.mp hn).2
            by_cases hlt : m < n
            · rw [ite_eq_left hlt]; simp [β', show n - m ≠ 0 by omega]
            · rw [ite_eq_right hlt]; simp [β', show n - m = 0 by omega]
          rw [hfilt]
          have himg : ∑ n ∈ S_pos, ‖β (n - m)‖ ^ 2 =
              ∑ r ∈ S_pos.image (fun n => n - m - 1), ‖β (r + 1)‖ ^ 2 := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hlt : m < n := (Finset.mem_filter.mp hn).2
              rw [show n - m - 1 + 1 = n - m by omega]
            · intro a ha b hb hab
              have ha' : m < a := (Finset.mem_filter.mp ha).2
              have hb' : m < b := (Finset.mem_filter.mp hb).2
              dsimp only at hab; omega
          rw [himg]
          exact (hβ_sq.sum_le_tsum _ fun _ _ => sq_nonneg _).trans hβ_norm.le
        have hmul := mul_le_mul_of_nonneg_left hβ'_sum (sq_nonneg ‖c‖)
        linarith
      -- Decompose `cprod β' WQ0 n` into the 4 shifted copies of `β'`.
      let t1 : ℕ → ℂ := fun n => if N ≤ n then Q N * β' (n - N) else 0
      let t2 : ℕ → ℂ := fun n => if N + k ≤ n then (-((ε_X : ℂ) / 5) * Q N) * β' (n - (N + k)) else 0
      let t3 : ℕ → ℂ := fun n => if N + 2 * k ≤ n then Q (N + 2 * k) * β' (n - (N + 2 * k)) else 0
      let t4 : ℕ → ℂ := fun n => if N + 3 * k ≤ n then (-((ε_X : ℂ) / 5) * Q (N + 2 * k)) * β' (n - (N + 3 * k)) else 0
      have hWQ0_decomp : ∀ n : ℕ, cprod β' WQ0 n = t1 n + t2 n + t3 n + t4 n := by
        intro n
        have hWQ0_val : ∀ r : ℕ, WQ0 r =
            (if r = N then Q N else 0) +
            (if r = N + k then -((ε_X : ℂ) / 5) * Q N else 0) +
            (if r = N + 2 * k then Q (N + 2 * k) else 0) +
            (if r = N + 3 * k then -((ε_X : ℂ) / 5) * Q (N + 2 * k) else 0) := fun r => by
          rw [show WQ0 r = cprod W Q0 r from rfl, hWQ_formula Q0 r]
          dsimp only [Q0]
          by_cases hkr : k ≤ r
          · rw [ite_eq_left hkr]
            have heq1 : r - k = N ↔ r = N + k := by omega
            have heq2 : r - k = N + 2 * k ↔ r = N + 3 * k := by omega
            simp only [heq1, heq2]
            split_ifs <;> ring
          · rw [ite_eq_right hkr, sub_zero]
            have hne1 : r ≠ N + k := by omega
            have hne2 : r ≠ N + 3 * k := by omega
            simp [hne1, hne2]
        have hshift_single : ∀ (m : ℕ) (c : ℂ),
            cprod (fun r => if r = m then c else 0) β' n = if m ≤ n then c * β' (n - m) else 0 := by
          intro m c
          dsimp only [cprod]
          by_cases hmn : m ≤ n
          · rw [ite_eq_left hmn, Finset.sum_eq_single m]
            · simp
            · intro r _ hrm; simp [hrm]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [ite_eq_right hmn]
            refine Finset.sum_eq_zero fun r hr => ?_
            have hlt : r < m := by have := Finset.mem_range.mp hr; omega
            simp [show r ≠ m by omega]
        rw [cprod_comm β' WQ0]
        dsimp only [cprod]
        simp_rw [hWQ0_val]
        have hsplit4 : ∑ r ∈ Finset.range (n + 1),
            ((if r = N then Q N else 0) +
             (if r = N + k then -((ε_X : ℂ) / 5) * Q N else 0) +
             (if r = N + 2 * k then Q (N + 2 * k) else 0) +
             (if r = N + 3 * k then -((ε_X : ℂ) / 5) * Q (N + 2 * k) else 0)) * β' (n - r) =
            (∑ r ∈ Finset.range (n + 1), (if r = N then Q N else 0) * β' (n - r)) +
            (∑ r ∈ Finset.range (n + 1), (if r = N + k then -((ε_X : ℂ) / 5) * Q N else 0) * β' (n - r)) +
            (∑ r ∈ Finset.range (n + 1), (if r = N + 2 * k then Q (N + 2 * k) else 0) * β' (n - r)) +
            (∑ r ∈ Finset.range (n + 1), (if r = N + 3 * k then -((ε_X : ℂ) / 5) * Q (N + 2 * k) else 0) * β' (n - r)) := by
          simp only [add_mul, Finset.sum_add_distrib]
        rw [hsplit4]
        change cprod (fun r => if r = N then Q N else 0) β' n +
          cprod (fun r => if r = N + k then -((ε_X : ℂ) / 5) * Q N else 0) β' n +
          cprod (fun r => if r = N + 2 * k then Q (N + 2 * k) else 0) β' n +
          cprod (fun r => if r = N + 3 * k then -((ε_X : ℂ) / 5) * Q (N + 2 * k) else 0) β' n = _
        rw [hshift_single, hshift_single, hshift_single, hshift_single]
      have herr_le : √(∑ n ∈ S_idx, ‖cprod β' WQ0 n‖ ^ 2) ≤ 6 / 25 := by
        have heq_sum : ∑ n ∈ S_idx, ‖cprod β' WQ0 n‖ ^ 2 =
            ∑ n ∈ S_idx, ‖(t1 n + t2 n + t3 n) + t4 n‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ => by rw [hWQ0_decomp n]
        rw [heq_sum]
        have htri1 := sqrt_sum_sq_add_le S_idx (fun n => t1 n + t2 n + t3 n) t4
        have htri2 := sqrt_sum_sq_add_le S_idx (fun n => t1 n + t2 n) t3
        have htri3 := sqrt_sum_sq_add_le S_idx t1 t2
        have hb1 := hshift_bound N (Q N)
        have hb2 := hshift_bound (N + k) (-((ε_X : ℂ) / 5) * Q N)
        have hb3 := hshift_bound (N + 2 * k) (Q (N + 2 * k))
        have hb4 := hshift_bound (N + 3 * k) (-((ε_X : ℂ) / 5) * Q (N + 2 * k))
        have hn2 : ‖-((ε_X : ℂ) / 5) * Q N‖ = 1 / 10 := by
          rw [norm_mul, norm_neg, norm_div, hε_norm, Complex.norm_ofNat, hQN_norm]; norm_num
        have hn4 : ‖-((ε_X : ℂ) / 5) * Q (N + 2 * k)‖ = 1 / 10 := by
          rw [norm_mul, norm_neg, norm_div, hε_norm, Complex.norm_ofNat, hQ2k_norm]; norm_num
        rw [hQN_norm] at hb1
        rw [hn2] at hb2
        rw [hQ2k_norm] at hb3
        rw [hn4] at hb4
        linarith
      -- Combine via reverse triangle inequality on `S_idx` + `{N}` to contradict `< 0.85`.
      have hR_S_eq : ∑ n ∈ S_idx, ‖R n‖ ^ 2 = ∑ n ∈ S_idx, ‖WQ n + cprod β' WQ0 n‖ ^ 2 :=
        Finset.sum_congr rfl fun n hn => by
          rw [hR_split n (Finset.mem_Icc.mp hn).2]
      have hrev := sqrt_sum_sq_sub_le S_idx WQ (cprod β' WQ0)
      rw [← hR_S_eq] at hrev
      have hsqrt_WQ : (103 : ℝ) / 100 ≤ √(∑ n ∈ S_idx, ‖WQ n‖ ^ 2) := by
        apply Real.le_sqrt_of_sq_le; linarith
      have hR_S_ge : (79 / 100 : ℝ) ^ 2 ≤ ∑ n ∈ S_idx, ‖R n‖ ^ 2 := by
        have h1 : (79 : ℝ) / 100 ≤ √(∑ n ∈ S_idx, ‖R n‖ ^ 2) := by linarith
        have hsq := pow_le_pow_left₀ (by norm_num) h1 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      have hN_notin : N ∉ S_idx := by simp [S_idx]
      have hbd := hR_le (insert N S_idx)
      rw [Finset.sum_insert hN_notin, hRN_eq, hQN_norm] at hbd
      linarith
  refine ⟨qZ N, qZ (N + 2 * k), hqN_abs, hq2k_abs, fun n => ?_⟩
  by_cases h1 : n = N
  · rw [h1, ite_eq_left rfl, ite_eq_right (by omega : N ≠ N + 2 * k), add_zero]
  · by_cases h2 : n = N + 2 * k
    · rw [h2, ite_eq_right (by omega : N + 2 * k ≠ N), ite_eq_left rfl, zero_add]
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      by_cases hlt : n < N
      · exact hstep1_lt n hlt
      · by_cases hmid : n < N + 2 * k
        · exact hstep2_mid n (by omega) hmid
        · exact hstep3_gt n (by omega)

/-! ### 2. Continuous Regularized Fiber Log and 1-Variable Discrete Test (`first_limit_second.tex` Section 5.1) -/

/-- For `F : Laurent (Index (m + 1))` and `δ > 0`, the regularized fiber log
`Φ_δ(y) = ∫ t : UnitAddCircle, (1 / 2) * log (‖F(t, y)‖^2 + δ)` is continuous on `Torus m`,
dominates `fiberLog F y` pointwise whenever `fiberPoly F y ≠ 0`, and integrates to
`∫ x : Torus (m + 1), (1 / 2) * log (‖F(x)‖^2 + δ)`. -/
private lemma regFiberLog_props {m : ℕ} {F : Laurent (Index (m + 1))}
    (hF0 : F ≠ 0) (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v) {δ : ℝ} (hδ : 0 < δ) :
    let Φ : Torus m → ℝ := fun y =>
      ∫ t : UnitAddCircle, (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons t y)‖ ^ 2 + δ)
    Continuous Φ ∧
    (∀ y : Torus m, (1 / 2 : ℝ) * Real.log δ ≤ Φ y) ∧
    (∀ᵐ y : Torus m, fiberLog F y ≤ Φ y) ∧
    (∫ y : Torus m, Φ y) =
      ∫ x : Torus (m + 1), (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + δ) := by
  intro Φ
  have hcons_cont : Continuous (fun p : UnitAddCircle × Torus m =>
      Fin.cons (α := fun _ : Fin (m + 1) => UnitAddCircle) p.1 p.2) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => simpa using continuous_fst
    | succ j =>
      simpa using (show Continuous (fun p : UnitAddCircle × Torus m => p.2 j) from
        (continuous_apply j).comp continuous_snd)
  let g_fn : UnitAddCircle × Torus m → ℝ := fun p =>
    (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons p.1 p.2)‖ ^ 2 + δ)
  have hg_cont : Continuous g_fn := by
    refine continuous_const.mul (Continuous.log ?_ fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne')
    exact (((torusEval F).continuous.comp hcons_cont).norm.pow 2).add continuous_const
  -- Continuity of `Φ` by dominated convergence on the compact torus.
  have hΦ_cont : Continuous Φ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    change Continuous (fun y : Torus m => ∫ t : UnitAddCircle, g_fn (t, y))
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : UnitAddCircle => C) ?_ ?_
      (integrable_const C) ?_
    · intro y
      exact (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall fun t => hC (t, y) (Set.mem_univ _)
    · exact Filter.Eventually.of_forall fun t =>
        hg_cont.comp (continuous_const.prodMk continuous_id)
  -- Lower bound `(1/2) log δ ≤ Φ y`.
  have hΦ_ge : ∀ y : Torus m, (1 / 2 : ℝ) * Real.log δ ≤ Φ y := fun y => by
    have hint : Integrable (fun t : UnitAddCircle =>
        (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons t y)‖ ^ 2 + δ)) volume :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc (1 / 2 : ℝ) * Real.log δ
        = ∫ _ : UnitAddCircle, ((1 / 2 : ℝ) * Real.log δ) := by
          rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      _ ≤ Φ y := MeasureTheory.integral_mono (integrable_const _) hint fun t => by
          have hle := Real.log_le_log hδ (le_add_of_nonneg_left (sq_nonneg ‖torusEval F (Fin.cons t y)‖))
          linarith
  -- A.e. domination `fiberLog F y ≤ Φ y` via Fubini on `(log_integrable hF0)`.
  let e : Torus (m + 1) ≃ᵐ UnitAddCircle × Torus m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0).symm
  have he_symm : ∀ p : UnitAddCircle × Torus m,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0).symm p = Fin.cons p.1 p.2 := fun p => by
    ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hΦ_dom : ∀ᵐ y : Torus m, fiberLog F y ≤ Φ y := by
    have hF_int := (log_integrable hF0).1
    have hF_ae := (log_integrable hF0).2
    have hprod_int : Integrable (fun p : UnitAddCircle × Torus m =>
        Real.log ‖torusEval F (Fin.cons p.1 p.2)‖) (volume.prod volume) := by
      have h1 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
      rw [Measure.volume_eq_prod] at h1
      simpa only [Function.comp_def, he_symm] using h1
    have hprod_ae : ∀ᵐ p : UnitAddCircle × Torus m ∂(volume.prod volume),
        ‖torusEval F (Fin.cons p.1 p.2)‖ ≠ 0 := by
      have h1 := hmp.quasiMeasurePreserving.ae hF_ae
      rw [Measure.volume_eq_prod] at h1
      simpa only [he_symm] using h1
    have hprod_int_swap : Integrable (fun p : Torus m × UnitAddCircle =>
        Real.log ‖torusEval F (Fin.cons p.2 p.1)‖) (volume.prod volume) := by
      have h1 := ((MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure (Torus m)))
        (ν := (volume : Measure UnitAddCircle))).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod_int
      simpa only [Function.comp_def, Prod.swap] using h1
    have hprod_ae_swap : ∀ᵐ p : Torus m × UnitAddCircle ∂(volume.prod volume),
        ‖torusEval F (Fin.cons p.2 p.1)‖ ≠ 0 := by
      have h1 := (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure (Torus m)))
        (ν := (volume : Measure UnitAddCircle))).quasiMeasurePreserving.ae hprod_ae
      simpa only [Prod.swap] using h1
    have hae_int : ∀ᵐ y : Torus m,
        Integrable (fun t : UnitAddCircle => Real.log ‖torusEval F (Fin.cons t y)‖) volume :=
      (MeasureTheory.integrable_prod_iff hprod_int_swap.aestronglyMeasurable).mp hprod_int_swap |>.1
    have hae_nz : ∀ᵐ y : Torus m, ∀ᵐ t : UnitAddCircle, ‖torusEval F (Fin.cons t y)‖ ≠ 0 :=
      MeasureTheory.Measure.ae_ae_of_ae_prod hprod_ae_swap
    filter_upwards [hae_int, hae_nz] with y hy_int hy_nz
    have hlog_eq : fiberLog F y =
        ∫ t : UnitAddCircle, Real.log ‖torusEval F (Fin.cons t y)‖ := by
      dsimp only [fiberLog]
      rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Polynomial.logMahlerMeasure_def]
      rw [circleAverage_def, smul_eq_mul]
      let g (θ : ℝ) : ℝ := Real.log ‖(fiberPoly F y).eval (circleMap 0 1 θ)‖
      have hsub := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := (1 : ℝ))
        (show 2 * π ≠ 0 by positivity)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ = _
      rw [← hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcircle : ∀ x : ℝ, g (2 * π * x) = Real.log ‖torusEval F (Fin.cons (x : UnitAddCircle) y)‖ := fun x => by
        dsimp only [g]; rw [← fiberPoly_eval hF_nn y (x : UnitAddCircle)]
        congr 2; rw [circleMap, zero_add, Complex.ofReal_one, one_mul,
          AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
      simp_rw [hcircle]
      change ∫ x in Set.Ioc (0 : ℝ) 1, Real.log ‖torusEval F (Fin.cons (x : UnitAddCircle) y)‖ =
        ∫ t : AddCircle (1 : ℝ), Real.log ‖torusEval F (Fin.cons t y)‖ ∂AddCircle.haarAddCircle
      rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
      have h := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
        (fun t : UnitAddCircle => Real.log ‖torusEval F (Fin.cons t y)‖)
      rwa [zero_add] at h
    rw [hlog_eq]
    have hint_rhs : Integrable (fun t : UnitAddCircle =>
        (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons t y)‖ ^ 2 + δ)) volume :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine MeasureTheory.integral_mono_ae hy_int hint_rhs ?_
    filter_upwards [hy_nz] with t ht
    have hpos : 0 < ‖torusEval F (Fin.cons t y)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
    have hsq : Real.log ‖torusEval F (Fin.cons t y)‖ =
        (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons t y)‖ ^ 2) := by
      rw [Real.log_pow]; ring
    rw [hsq]
    have hle := Real.log_le_log (sq_pos_of_pos hpos) (le_add_of_nonneg_right hδ.le)
    linarith
  -- Fubini identity for `∫ y, Φ y`.
  have hΦ_fub : (∫ y : Torus m, Φ y) =
      ∫ x : Torus (m + 1), (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + δ) := by
    have hint_prod : Integrable (fun p : UnitAddCircle × Torus m =>
        (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons p.1 p.2)‖ ^ 2 + δ)) (volume.prod volume) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc (∫ y : Torus m, Φ y)
        = ∫ p : UnitAddCircle × Torus m,
            (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons p.1 p.2)‖ ^ 2 + δ) ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod_symm _ hint_prod).symm
      _ = ∫ p : UnitAddCircle × Torus m,
            (1 / 2 : ℝ) * Real.log (‖torusEval F (e.symm p)‖ ^ 2 + δ) ∂(volume.prod volume) := by
          dsimp only [e]; simp_rw [he_symm]
      _ = ∫ x : Torus (m + 1), (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + δ) :=
          hmp.integral_comp' (g := fun x => (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + δ))
  exact ⟨hΦ_cont, hΦ_ge, hΦ_dom, hΦ_fub⟩

/-- Regularized log integral converges to `logMeasure F` as `δ = 1 / (n + 1) → 0+`. -/
private lemma tendsto_regLog_logMeasure {s : ℕ} {F : Laurent (Index s)} (hF0 : F ≠ 0) :
    Tendsto (fun n : ℕ =>
        ∫ x : Torus s, (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (logMeasure F)) := by
  have hF_int := (log_integrable hF0).1
  have hF_ae := (log_integrable hF0).2
  set M_F := ‖torusEval F‖ ^ 2 + 1
  have hM_ge1 : 1 ≤ M_F := by dsimp only [M_F]; linarith [sq_nonneg ‖torusEval F‖]
  have hdom_int : Integrable (fun x : Torus s =>
      |Real.log ‖torusEval F x‖| + (1 / 2 : ℝ) * Real.log (M_F + 1)) volume :=
    hF_int.abs.add (integrable_const _)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x : Torus s => |Real.log ‖torusEval F x‖| + (1 / 2 : ℝ) * Real.log (M_F + 1))
    (fun n => ?_) hdom_int (fun n => ?_) ?_
  · exact (continuous_const.mul (Continuous.log (((torusEval F).continuous.norm.pow 2).add continuous_const)
      fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne')).aestronglyMeasurable
  · filter_upwards [hF_ae] with x hx
    have hpos : 0 < ‖torusEval F x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    have hnorm_le : ‖torusEval F x‖ ≤ ‖torusEval F‖ := ContinuousMap.norm_coe_le_norm (torusEval F) x
    have hsq_le : ‖torusEval F x‖ ^ 2 ≤ M_F := by
      dsimp only [M_F]; nlinarith [norm_nonneg (torusEval F x)]
    have hinv_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hlo : Real.log ‖torusEval F x‖ ≤
        (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + 1 / ((n : ℝ) + 1)) := by
      rw [show Real.log ‖torusEval F x‖ = (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2) by
        rw [Real.log_pow]; ring]
      have h1 := Real.log_le_log (sq_pos_of_pos hpos)
        (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)))
      linarith
    have hhi : (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + 1 / ((n : ℝ) + 1)) ≤
        (1 / 2 : ℝ) * Real.log (M_F + 1) := by
      have := Real.log_le_log (by positivity) (by linarith : ‖torusEval F x‖ ^ 2 + 1 / ((n : ℝ) + 1) ≤ M_F + 1)
      linarith
    have hlogM_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (M_F + 1) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log ‖torusEval F x‖)], by linarith [abs_nonneg (Real.log ‖torusEval F x‖)]⟩
  · filter_upwards [hF_ae] with x hx
    have hpos : 0 < ‖torusEval F x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    have hsq_pos : 0 < ‖torusEval F x‖ ^ 2 := sq_pos_of_pos hpos
    have h0 : Tendsto (fun n : ℕ => ‖torusEval F x‖ ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖torusEval F x‖ ^ 2 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h0
    have h1 := ((Real.continuousAt_log hsq_pos.ne').tendsto.comp h0).const_mul (1 / 2 : ℝ)
    simpa only [Function.comp_def, Real.log_pow, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * (2 * Real.log ‖torusEval F x‖) = Real.log ‖torusEval F x‖ by ring] using h1

/-- Helper: `√(a ^ 2 + ε) - a ≤ √ε` for `a ≥ 0` and `ε ≥ 0`. -/
private lemma sqrt_sq_add_sub_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    √(a ^ 2 + ε) - a ≤ √ε := by
  have h1 : √(a ^ 2 + ε) ≤ a + √ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hsq : (a + √ε) ^ 2 = a ^ 2 + 2 * a * √ε + ε := by
      have : √ε ^ 2 = ε := Real.sq_sqrt hε
      nlinarith
    have hnn : 0 ≤ 2 * a * √ε := by positivity
    linarith
  linarith

/-- Helper: `Real.exp (39 / 1000) < 104 / 100` (from `Real.exp_bound` at `n = 4`). -/
private lemma exp_039_lt_104 : Real.exp (39 / 1000 : ℝ) < 104 / 100 := by
  have hbd := Real.exp_bound (x := (39 / 1000 : ℝ)) (n := 4)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
  have hup := (abs_le.mp hbd).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add] at hup
  norm_num at hup
  linarith

/-- Helper: `polyToLaurent1` is multiplicative on `ℤ[X]`. -/
private lemma polyToLaurent1_mul (P Q : ℤ[X]) :
    polyToLaurent1 (P * Q) = polyToLaurent1 P * polyToLaurent1 Q := by
  have hlin : ∀ (R : ℤ[X]), polyToLaurent1 R =
      AddMonoidAlgebra.mapDomainRingHom ℤ idx1Hom (Polynomial.toLaurent R) := fun R => by
    induction R using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : polyToLaurent1 (p + q) = polyToLaurent1 p + polyToLaurent1 q := by
        ext u
        have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
        rw [hu_eq]
        change _ = (polyToLaurent1 p).coeff _ + (polyToLaurent1 q).coeff _
        by_cases hn : 0 ≤ ofLex u 0
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, ofLex u 0 = (m : ℤ) :=
            ⟨(ofLex u 0).toNat, (Int.toNat_of_nonneg hn).symm⟩
          rw [hm, polyToLaurent1_coeff_nat, polyToLaurent1_coeff_nat, polyToLaurent1_coeff_nat,
            Polynomial.coeff_add]
        · rw [polyToLaurent1_coeff_neg _ _ (by omega), polyToLaurent1_coeff_neg _ _ (by omega),
            polyToLaurent1_coeff_neg _ _ (by omega), add_zero]
      rw [hadd, hp, hq, map_add, map_add]
    | monomial n a =>
      have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n :=
        (Polynomial.C_mul_X_pow_eq_monomial).symm
      rw [hmon, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
      have hC_single : (LaurentPolynomial.C a : LaurentPolynomial ℤ) = AddMonoidAlgebra.single (0 : ℤ) a := by
        rw [LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [hC_single, LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      change polyToLaurent1 (Polynomial.C a * Polynomial.X ^ n) =
        AddMonoidAlgebra.mapDomain idx1Hom (AddMonoidAlgebra.single (n : ℤ) a)
      rw [AddMonoidAlgebra.mapDomain_single]
      ext u
      have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
      rw [hu_eq]
      change _ = (Finsupp.single (idx1 (n : ℤ)) a) (idx1 (ofLex u 0))
      rw [Finsupp.single_apply]
      by_cases hn : 0 ≤ ofLex u 0
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, ofLex u 0 = (m : ℤ) :=
          ⟨(ofLex u 0).toNat, (Int.toNat_of_nonneg hn).symm⟩
        rw [hm, polyToLaurent1_coeff_nat, Polynomial.coeff_C_mul_X_pow]
        have hiff : (idx1 (m : ℤ) = idx1 (n : ℤ)) ↔ m = n := by
          constructor
          · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          · intro h; rw [h]
        simp only [hiff]
      · rw [polyToLaurent1_coeff_neg _ _ (by omega)]
        have hne : idx1 (ofLex u 0) ≠ idx1 (n : ℤ) := fun h => by
          have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
        exact (ite_eq_right hne).symm
  rw [hlin (P * Q), hlin P, hlin Q, map_mul, map_mul]

/-- Energy-test helper for `discrete_test_1d`: produces `β : ℕ → ℂ` satisfying the hypotheses
of `discrete_three_step_elim` via `Manuscript.D23.stage` and `fiber_second_coeff_soft_bound`. -/
private lemma discrete_test_1d_energy {j k N : ℕ} (hj : 1 ≤ j) (hk_pos : 1 ≤ k)
    {F G : Laurent (Index 2)}
    (hF0 : F ≠ 0)
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus 2, ‖torusEval F x‖ = ‖torusEval G x‖)
    (hlog_strict : logMeasure F < (32315 : ℝ) / 100000)
    (hA0 : layer F 0 ≠ 0)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    {a₁ a₂ s₁ s₂ ε_X v_min sA : ℤ}
    (hk_eq : (k : ℤ) = a₂ - a₁)
    (hε_def : ε_X = s₁ * s₂) (hε_X : |ε_X| = 1)
    (hs₁ : |s₁| = 1) (_hs₂ : |s₂| = 1) (hsA : |sA| = 1)
    (hD_eq : layer F j - layer G j =
      (AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) * layer F 0)
    (hinter : ∀ i, 1 ≤ i → i < j →
      layer F (j + i) - layer G (j + i) -
        (AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) * layer G i = 0)
    {A_poly S_poly : ℤ[X]}
    (hA_poly_c0 : A_poly.coeff 0 = 1)
    (hA_poly_laur : polyToLaurent1 A_poly = AddMonoidAlgebra.single (idx1 (-v_min)) sA * layer F 0)
    (hS_laur_shift : polyToLaurent1 S_poly = AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 *
      ((2 : ℤ) • (AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA *
        (layer F (2 * j) - layer G (2 * j) -
          (AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) * layer G j)) -
        polyToLaurent1 A_poly * (1 + AddMonoidAlgebra.single (idx1 (k : ℤ)) ε_X) ^ 2)) :
    ∃ β : ℕ → ℂ, β 0 = 1 ∧
      Summable (fun n => ‖β (n + 1)‖ ^ 2) ∧
      (∑' n, ‖β (n + 1)‖ ^ 2) < 4 / 100 ∧
      ∀ T : Finset ℕ,
        let W : ℕ → ℂ := fun n => (if n = 0 then (1 : ℂ) else 0) - (if n = k then ((ε_X : ℂ) / 5) else 0)
        ∑ n ∈ T, ‖cprod (cprod β W) (fun n => (formalQuotZ A_poly S_poly n : ℂ) / 2) n‖ ^ 2 < 85 / 100 := by
  set A := layer F 0
  set d_laur : Laurent (Index 1) :=
    AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂
  set R_2j : Laurent (Index 1) := layer F (2 * j) - layer G (2 * j) - d_laur * layer G j
  let X_laur : Laurent (Index 1) := AddMonoidAlgebra.single (idx1 (k : ℤ)) ε_X
  let S_laur : Laurent (Index 1) :=
    (2 : ℤ) • (AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA * R_2j) -
      polyToLaurent1 A_poly * (1 + X_laur) ^ 2
  have hs1_sq : s₁ * s₁ = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₁ with h | h <;> simp [h]
  have hA_int := (log_integrable hA0).1
  have hA_ae := (log_integrable hA0).2
  have hd_ne0 : d_laur ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Laurent (Index 1) => R.coeff (idx1 a₁)) h0
    change (Finsupp.single (idx1 a₁) s₁ + Finsupp.single (idx1 a₂) s₂ : Index 1 →₀ ℤ) (idx1 a₁) =
      (0 : Index 1 →₀ ℤ) (idx1 a₁) at hc
    have hne : idx1 a₁ ≠ idx1 a₂ := fun h => by
      have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
    rw [add_apply, Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl,
      ite_eq_right hne, add_zero, zero_apply] at hc
    rw [hc, abs_zero] at hs₁; norm_num at hs₁
  have hd_ae := (log_integrable hd_ne0).2
  obtain ⟨hℓ_int, hF_fub⟩ := logMeasure_eq_integral_fiberLog hF0 hF_nn
  let p_fn : Torus 1 → ℝ := fun y => ‖torusEval d_laur y‖ / 4
  let x_fn : Torus 1 → ℝ := fun y => Real.arsinh (p_fn y)
  let u_fn : Torus 1 → ℝ := fun y => (fiberLog F y - Real.log ‖torusEval A y‖) - x_fn y
  have hp_cont : Continuous p_fn := ((torusEval d_laur).continuous.norm).div_const 4
  have hx_cont : Continuous x_fn := Real.continuous_arsinh.comp hp_cont
  have hx_int : Integrable x_fn volume :=
    hx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu_int : Integrable u_fn volume := (hℓ_int.sub hA_int).sub hx_int
  have hA_poly_norm : ∀ y : Torus 1, ‖torusEval (polyToLaurent1 A_poly) y‖ = ‖torusEval A y‖ := fun y => by
    rw [hA_poly_laur, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply,
      torusEval_single, norm_mul, norm_mul, Complex.norm_intCast, char_norm, mul_one]
    have : |(sA : ℝ)| = 1 := by exact_mod_cast hsA
    rw [this, one_mul]
  have hp_char : ∀ y : Torus 1,
      p_fn y = ‖(1 : ℂ) + (ε_X : ℂ) * charF (idx1 (k : ℤ)) y‖ / 4 := fun y => by
    dsimp only [p_fn]; congr 1
    have hd_ev : torusEval d_laur y =
        (s₁ : ℂ) * charF (idx1 a₁) y + (s₂ : ℂ) * charF (idx1 a₂) y := by
      dsimp only [d_laur]
      rw [← evalHom_apply, map_add, evalHom_apply, evalHom_apply, torusEval_single, torusEval_single]
    have hch : charF (idx1 a₁) y * charF (idx1 (k : ℤ)) y = charF (idx1 a₂) y := by
      have hidx : idx1 a₁ + idx1 (k : ℤ) = idx1 a₂ := by
        apply ofLex.injective; ext i; fin_cases i
        change ofLex (idx1 a₁) 0 + ofLex (idx1 (k : ℤ)) 0 = ofLex (idx1 a₂) 0
        rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; omega
      rw [← char_add, hidx]
    have hfac : (s₁ : ℂ) * charF (idx1 a₁) y + (s₂ : ℂ) * charF (idx1 a₂) y =
        ((s₁ : ℂ) * charF (idx1 a₁) y) * ((1 : ℂ) + (ε_X : ℂ) * charF (idx1 (k : ℤ)) y) := by
      rw [mul_add, mul_one]; congr 1
      have hs1C : (s₁ : ℂ) * (s₁ : ℂ) = 1 := by exact_mod_cast hs1_sq
      rw [hε_def]; push_cast
      calc (s₂ : ℂ) * charF (idx1 a₂) y
          = ((s₁ : ℂ) * (s₁ : ℂ)) * (s₂ : ℂ) * (charF (idx1 a₁) y * charF (idx1 (k : ℤ)) y) := by
            rw [hs1C, one_mul, hch]
        _ = (s₁ : ℂ) * charF (idx1 a₁) y * ((s₁ : ℂ) * (s₂ : ℂ) * charF (idx1 (k : ℤ)) y) := by ring
    have hs1n : ‖(s₁ : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hs₁
    rw [hd_ev, hfac, norm_mul, norm_mul, hs1n, char_norm, one_mul, one_mul]
  have hp_le_half : ∀ y : Torus 1, p_fn y ≤ 1 / 2 := fun y => by
    rw [hp_char y]
    have hεn : ‖(ε_X : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hε_X
    have h1 : ‖(1 : ℂ) + (ε_X : ℂ) * charF (idx1 (k : ℤ)) y‖ ≤ 2 := by
      calc ‖(1 : ℂ) + (ε_X : ℂ) * charF (idx1 (k : ℤ)) y‖
          ≤ ‖(1 : ℂ)‖ + ‖(ε_X : ℂ) * charF (idx1 (k : ℤ)) y‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, norm_mul, hεn, char_norm]; norm_num
    linarith only [h1]
  have hx_mean_gt : (31016 : ℝ) / 100000 < ∫ y : Torus 1, x_fn y := by
    have hεn : ‖(ε_X : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hε_X
    have hne : idx1 (k : ℤ) ≠ 0 := fun h => by
      have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1] at this; change (k : ℤ) = 0 at this; omega
    have hg_cont : Continuous (fun z : ℂ => Real.arsinh (‖(1 : ℂ) + z‖ / 4)) :=
      Real.continuous_arsinh.comp (((continuous_const.add continuous_id).norm).div_const 4)
    have hres := integral_comp_charF_eq (g := fun z : ℂ => Real.arsinh (‖(1 : ℂ) + z‖ / 4)) hne hεn hg_cont
    have heq : (∫ y : Torus 1, x_fn y) =
        ∫ t : UnitAddCircle, Real.arsinh (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) := by
      calc (∫ y : Torus 1, x_fn y)
          = ∫ y : Torus 1, Real.arsinh (‖(1 : ℂ) + (ε_X : ℂ) * charF (idx1 (k : ℤ)) y‖ / 4) :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by
              dsimp only [x_fn]; rw [hp_char y])
        _ = _ := hres
    rw [heq]; exact mean_arsinh_one_add_gt
  have hu_nn : ∀ᵐ y : Torus 1, 0 ≤ u_fn y := by
    filter_upwards [hA_ae] with y hyA
    have hA_ne : torusEval A y ≠ 0 := norm_ne_zero_iff.mp hyA
    have hA_pos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr hA_ne
    have hfib := fiber_wiener_sinh_bound hj hF_nn hG_nn hnorm_eq heq_lt y hA_ne
    have hD_norm : ‖torusEval (layer F j - layer G j) y‖ / (4 * ‖torusEval A y‖) = p_fn y := by
      rw [hD_eq, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply, norm_mul]
      dsimp only [p_fn]; field_simp [hA_pos.ne']
    have hle := hfib.2.2
    rw [hD_norm] at hle
    dsimp only [u_fn, x_fn]; linarith only [hle]
  set Δ := ∫ y : Torus 1, u_fn y
  have hΔ_nn : 0 ≤ Δ := MeasureTheory.integral_nonneg_of_ae hu_nn
  have hA_nn : 0 ≤ logMeasure A := logMeasure_nonneg hA0
  have hΔ_eq : Δ = logMeasure F - logMeasure A - ∫ y : Torus 1, x_fn y := by
    have hi1 : Integrable (fun y : Torus 1 => fiberLog F y - Real.log ‖torusEval A y‖) volume :=
      hℓ_int.sub hA_int
    have h1 : (∫ y : Torus 1, u_fn y) =
        (∫ y : Torus 1, fiberLog F y - Real.log ‖torusEval A y‖) - ∫ y : Torus 1, x_fn y :=
      MeasureTheory.integral_sub hi1 hx_int
    have h2 : (∫ y : Torus 1, fiberLog F y - Real.log ‖torusEval A y‖) =
        (∫ y : Torus 1, fiberLog F y) - logMeasure A :=
      MeasureTheory.integral_sub hℓ_int hA_int
    dsimp only [Δ]; rw [h1, h2, ← hF_fub]
  have hslack_1d : logMeasure A + Δ < (13 : ℝ) / 1000 := by linarith only [hΔ_eq, hlog_strict, hx_mean_gt]
  have hΔ_lt : Δ < (13 : ℝ) / 1000 := by linarith only [hslack_1d, hA_nn]
  -- Weight polynomial `W5_poly = 5 - ε_X * X^k` satisfies `‖W5(y)/5‖^2 = 36/25 - (16/5) p(y)^2`.
  let W5_poly : ℤ[X] := Polynomial.C 5 - Polynomial.C ε_X * Polynomial.X ^ k
  have hW5_norm_sq : ∀ y : Torus 1,
      ‖torusEval (polyToLaurent1 W5_poly) y‖ ^ 2 / 25 = 36 / 25 - (16 / 5 : ℝ) * (p_fn y) ^ 2 := fun y => by
    have hW5_laur : polyToLaurent1 W5_poly =
        AddMonoidAlgebra.single (idx1 0) 5 - AddMonoidAlgebra.single (idx1 (k : ℤ)) ε_X := by
      ext u
      have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
      rw [hu_eq]
      set n := ofLex u 0
      change _ = (Finsupp.single (idx1 0) (5 : ℤ) - Finsupp.single (idx1 (k : ℤ)) ε_X) (idx1 n)
      rw [sub_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hn : 0 ≤ n
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
        rw [hm, polyToLaurent1_coeff_nat]
        dsimp only [W5_poly]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
        have h1 : (idx1 (m : ℤ) = idx1 0) ↔ m = 0 := by
          constructor
          · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          · intro h; rw [h]; rfl
        have h2 : (idx1 (m : ℤ) = idx1 (k : ℤ)) ↔ m = k := by
          constructor
          · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          · intro h; rw [h]
        simp only [h1, h2]
      · rw [polyToLaurent1_coeff_neg _ _ (by omega)]
        have hne1 : idx1 n ≠ idx1 0 := fun h => by
          have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
        have hne2 : idx1 n ≠ idx1 (k : ℤ) := fun h => by
          have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
        rw [ite_eq_right hne1, ite_eq_right hne2, sub_zero]
    have hW5_ev : torusEval (polyToLaurent1 W5_poly) y =
        (5 : ℂ) - (ε_X : ℂ) * charF (idx1 (k : ℤ)) y := by
      rw [hW5_laur, ← evalHom_apply, map_sub, evalHom_apply, evalHom_apply,
        torusEval_single, torusEval_single]
      have hch0 : charF (idx1 0) y = 1 := by
        have : idx1 0 = 0 := (idx1_eq_zero_iff 0).mpr rfl
        rw [this, char_zero]
      rw [hch0, mul_one]; norm_num
    set z : ℂ := (ε_X : ℂ) * charF (idx1 (k : ℤ)) y
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [norm_mul, Complex.norm_intCast, char_norm, mul_one]; exact_mod_cast hε_X
    have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : ‖z‖ ^ 2 = 1 := by rw [hz_norm, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith only [h1]
    have hp_sq : (p_fn y) ^ 2 = (1 + z.re) / 8 := by
      rw [hp_char y, div_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith only [hz_sq]
    have hre5 : ((5 : ℂ) - z).re = 5 - z.re := by simp
    have him5 : ((5 : ℂ) - z).im = -z.im := by simp
    rw [hW5_ev, Complex.sq_norm, Complex.normSq_apply, hre5, him5]
    nlinarith only [hz_sq, hp_sq]
  -- Choose `δ > 0` so `(3/2) * ∫ Φ_δ - (1/2) * logMeasure A - (3/2) * ∫ x_fn < 195 / 10000`.
  have hbase_lt : (3 / 2 : ℝ) * logMeasure F - (1 / 2 : ℝ) * logMeasure A -
      (3 / 2 : ℝ) * (∫ y : Torus 1, x_fn y) < 195 / 10000 := by
    linarith only [hΔ_eq, hslack_1d, hA_nn]
  have hlim_δ := tendsto_regLog_logMeasure hF0
  have hlim_lin : Tendsto (fun m : ℕ =>
      (3 / 2 : ℝ) * (∫ x : Torus 2, (1 / 2 : ℝ) * Real.log (‖torusEval F x‖ ^ 2 + 1 / ((m : ℝ) + 1))) -
        (1 / 2 : ℝ) * logMeasure A - (3 / 2 : ℝ) * (∫ y : Torus 1, x_fn y))
      atTop (𝓝 ((3 / 2 : ℝ) * logMeasure F - (1 / 2 : ℝ) * logMeasure A -
        (3 / 2 : ℝ) * (∫ y : Torus 1, x_fn y))) :=
    ((hlim_δ.const_mul (3 / 2 : ℝ)).sub tendsto_const_nhds).sub tendsto_const_nhds
  obtain ⟨m₀, hm₀⟩ := (hlim_lin.eventually (gt_mem_nhds hbase_lt)).exists
  set δ : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨hΦ_cont, hΦ_ge, hΦ_dom, hΦ_fub⟩ := regFiberLog_props hF0 hF_nn hδ_pos
  let Φ : Torus 1 → ℝ := fun y =>
    ∫ t : UnitAddCircle, (1 / 2 : ℝ) * Real.log (‖torusEval F (Fin.cons t y)‖ ^ 2 + δ)
  have hΦ_int_lt : (3 / 2 : ℝ) * (∫ y : Torus 1, Φ y) - (1 / 2 : ℝ) * logMeasure A -
      (3 / 2 : ℝ) * (∫ y : Torus 1, x_fn y) < 195 / 10000 := by
    rw [hΦ_fub]; exact hm₀
  -- Constants independent of `ε > 0` for the error term `√ε * C_err`.
  set C_δ : ℝ := Real.exp (-(3 / 2 : ℝ) * Real.log δ + 3 * Real.arsinh (1 / 2))
  have hCδ_pos : 0 < C_δ := Real.exp_pos _
  have hexp_Φ_le : ∀ y : Torus 1, Real.exp (-3 * Φ y + 3 * x_fn y) ≤ C_δ := fun y => by
    apply Real.exp_le_exp.mpr
    have h1 := hΦ_ge y
    have h2 : x_fn y ≤ Real.arsinh (1 / 2) := Real.arsinh_strictMono.monotone (hp_le_half y)
    linarith only [h1, h2]
  set M_A : ℝ := ‖torusEval A‖ + 1
  set M_WS : ℝ := ‖torusEval (polyToLaurent1 (W5_poly * S_poly))‖ + 1
  have hMA_pos : 0 < M_A := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hMWS_pos : 0 < M_WS := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hgap1 : 0 < (104 / 100 : ℝ) - Real.exp (39 / 1000 : ℝ) := by linarith only [exp_039_lt_104]
  have hgap2 : 0 < (85 / 100 : ℝ) - Real.exp (39 / 1000 : ℝ) * (128 * (13 / 1000) * (49 / 100)) := by
    linarith only [energy_const_lt_85]
  set B_err : ℝ := max (M_A ^ 2 * C_δ) ((M_WS ^ 2 / 100) * C_δ) + 1
  have hBerr_pos : 0 < B_err := by
    have : 0 ≤ max (M_A ^ 2 * C_δ) ((M_WS ^ 2 / 100) * C_δ) := by positivity
    linarith only [this]
  set η_tol : ℝ := min ((104 / 100 - Real.exp (39 / 1000)) / (2 * Real.exp (39 / 1000) * B_err))
    ((85 / 100 - Real.exp (39 / 1000) * (128 * (13 / 1000) * (49 / 100))) / (2 * Real.exp (39 / 1000) * B_err))
  have hη_pos : 0 < η_tol := lt_min (div_pos hgap1 (by positivity)) (div_pos hgap2 (by positivity))
  set ε : ℝ := η_tol ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos hη_pos
  have hsqrt_ε : √ε = η_tol := Real.sqrt_sq hη_pos.le
  -- Define continuous weight `w = (3/2) Φ - (1/2) Ψ_ε - (3/2) x_fn` on `Torus 1`.
  let Ψ : Torus 1 → ℝ := fun y => (1 / 2 : ℝ) * Real.log (‖torusEval A y‖ ^ 2 + ε)
  have hΨ_cont : Continuous Ψ :=
    continuous_const.mul (Continuous.log (((torusEval A).continuous.norm.pow 2).add continuous_const)
      fun y => (add_pos_of_nonneg_of_pos (sq_nonneg _) hε_pos).ne')
  have hΨ_ge : ∀ᵐ y : Torus 1, Real.log ‖torusEval A y‖ ≤ Ψ y := by
    filter_upwards [hA_ae] with y hyA
    have hpos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
    rw [show Real.log ‖torusEval A y‖ = (1 / 2 : ℝ) * Real.log (‖torusEval A y‖ ^ 2) by
      rw [Real.log_pow]; ring]
    have hle := Real.log_le_log (sq_pos_of_pos hpos) (le_add_of_nonneg_right hε_pos.le)
    dsimp only [Ψ]; linarith only [hle]
  have hΨ_int_ge : logMeasure A ≤ ∫ y : Torus 1, Ψ y :=
    MeasureTheory.integral_mono_ae hA_int
      (hΨ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hΨ_ge
  let w_real : Torus 1 → ℝ := fun y => (3 / 2 : ℝ) * Φ y - (1 / 2 : ℝ) * Ψ y - (3 / 2 : ℝ) * x_fn y
  have hw_cont : Continuous w_real :=
    ((continuous_const.mul hΦ_cont).sub (continuous_const.mul hΨ_cont)).sub (continuous_const.mul hx_cont)
  let w_trig : Manuscript.D23.Trig 1 := ⟨fun y => Complex.ofReal (w_real y), Complex.continuous_ofReal.comp hw_cont⟩
  have hw_real_conj : ∀ y, conj (w_trig y) = w_trig y := fun y => Complex.conj_ofReal _
  have hw_cf0 : (Manuscript.D23.cf w_trig 0).re = ∫ y : Torus 1, w_real y := by
    have h0 : Manuscript.D23.cf w_trig 0 = ∫ y : Torus 1, ((w_real y : ℝ) : ℂ) := by
      unfold Manuscript.D23.cf
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [ofLex_zero, neg_zero, mFourier_zero, one_apply, one_smul]; rfl
    rw [h0]
    have hof : (∫ y : Torus 1, ((w_real y : ℝ) : ℂ)) = ((∫ y : Torus 1, w_real y : ℝ) : ℂ) := by
      rw [show (fun y : Torus 1 => ((w_real y : ℝ) : ℂ)) = fun y => RCLike.ofReal (K := ℂ) (w_real y) from rfl,
        integral_ofReal]; rfl
    rw [hof, Complex.ofReal_re]
  have hw_int_lt : 2 * (Manuscript.D23.cf w_trig 0).re < 39 / 1000 := by
    rw [hw_cf0]
    have hiΦ : Integrable Φ volume := hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiΨ : Integrable Ψ volume := hΨ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun y : Torus 1 => (3 / 2 : ℝ) * Φ y - (1 / 2 : ℝ) * Ψ y) volume :=
      (hiΦ.const_mul _).sub (hiΨ.const_mul _)
    have hsplit1 : (∫ y : Torus 1, w_real y) =
        (∫ y : Torus 1, (3 / 2 : ℝ) * Φ y - (1 / 2 : ℝ) * Ψ y) - ∫ y : Torus 1, (3 / 2 : ℝ) * x_fn y :=
      MeasureTheory.integral_sub hi1 (hx_int.const_mul _)
    have hsplit2 : (∫ y : Torus 1, (3 / 2 : ℝ) * Φ y - (1 / 2 : ℝ) * Ψ y) =
        (∫ y : Torus 1, (3 / 2 : ℝ) * Φ y) - ∫ y : Torus 1, (1 / 2 : ℝ) * Ψ y :=
      MeasureTheory.integral_sub (hiΦ.const_mul _) (hiΨ.const_mul _)
    rw [hsplit1, hsplit2,
      MeasureTheory.integral_const_mul (3 / 2 : ℝ) Φ,
      MeasureTheory.integral_const_mul (1 / 2 : ℝ) Ψ,
      MeasureTheory.integral_const_mul (3 / 2 : ℝ) x_fn]
    linarith only [hΦ_int_lt, hΨ_int_ge]
  -- Choose stage `n₀` large enough so `2 * (cf w_trig 0).re + 2 * stageError w_trig n₀ < 39 / 1000`.
  have hstage_err_tendsto : Tendsto (fun n => 2 * (Manuscript.D23.cf w_trig 0).re +
      2 * Manuscript.D23.stageError w_trig n) atTop (𝓝 (2 * (Manuscript.D23.cf w_trig 0).re)) := by
    have h0 : Tendsto (fun n => Manuscript.D23.stageError w_trig n) atTop (𝓝 0) := by
      simpa only [Manuscript.D23.stageError, sub_self, norm_zero] using
        ((Manuscript.D23.fejer_tendsto w_trig).const_sub w_trig).norm
    have h1 := (h0.const_mul 2).const_add (2 * (Manuscript.D23.cf w_trig 0).re)
    simpa only [mul_zero, add_zero] using h1
  obtain ⟨n₀, hn₀⟩ := (hstage_err_tendsto.eventually (gt_mem_nhds hw_int_lt)).exists
  set st := Manuscript.D23.stage w_trig n₀
  have hst_norm_sq : ∀ y : Torus 1,
      ‖st y‖ ^ 2 ≤ Real.exp (39 / 1000 : ℝ) * Real.exp (-2 * w_real y) := fun y => by
    have h2 : ‖st y‖ ^ 2 = Real.exp (2 * (Manuscript.D23.cf w_trig 0).re -
        2 * (Manuscript.D23.meanOp (Manuscript.D23.cube 1 n₀) w_trig y).re) := by
      dsimp only [st]
      rw [Manuscript.D23.stage, Manuscript.D23.multiplier_norm (Manuscript.D23.cube_pos 1 n₀) hw_real_conj,
        ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    have herr : w_real y - (Manuscript.D23.meanOp (Manuscript.D23.cube 1 n₀) w_trig y).re ≤
        Manuscript.D23.stageError w_trig n₀ := by
      have h := (Complex.re_le_norm _).trans
        ((w_trig - Manuscript.D23.meanOp (Manuscript.D23.cube 1 n₀) w_trig).norm_coe_le_norm y)
      simpa [Manuscript.D23.stageError, w_trig] using h
    rw [h2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hn₀, herr])
  -- Pointwise identity: `exp (-2 * w_real y) = √(|A(y)|^2 + ε) * exp (-3 * Φ y + 3 * x_fn y)`.
  have hexp_w_eq : ∀ y : Torus 1,
      Real.exp (-2 * w_real y) = √(‖torusEval A y‖ ^ 2 + ε) * Real.exp (-3 * Φ y + 3 * x_fn y) := fun y => by
    have h1 : -2 * w_real y = Ψ y + (-3 * Φ y + 3 * x_fn y) := by dsimp only [w_real]; ring
    rw [h1, Real.exp_add]
    congr 1
    dsimp only [Ψ]
    rw [show (1 / 2 : ℝ) * Real.log (‖torusEval A y‖ ^ 2 + ε) =
      Real.log (√(‖torusEval A y‖ ^ 2 + ε)) by rw [Real.log_sqrt (by positivity)]; ring,
      Real.exp_log (Real.sqrt_pos.mpr (by positivity))]
  -- Extract `β` and verify `β 0 = 1`, `‖β - 1‖_2^2 < 0.04`, and `‖R‖_2^2 < 0.85`.
  have hst_neg : ∀ r : ℤ, r < 0 → Manuscript.D23.cf st (idx1 r) = 0 := fun r hr => by
    have hle : idx1 r ≤ 0 := (idx1_le_zero_iff r).mpr hr.le
    have hne : idx1 r ≠ 0 := fun h => hr.ne ((idx1_eq_zero_iff r).mp h)
    dsimp only [st]
    rw [Manuscript.D23.stage, Manuscript.D23.multiplier_coeff _ _ _ hle, ite_eq_right hne]
  have hst_0 : Manuscript.D23.cf st (idx1 0) = 1 := by
    have h0 : idx1 0 = 0 := (idx1_eq_zero_iff 0).mpr rfl
    dsimp only [st]
    rw [h0, Manuscript.D23.stage, Manuscript.D23.multiplier_coeff _ _ 0 le_rfl, ite_eq_left rfl]
  let h_seq : ℕ → ℂ := fun r => Manuscript.D23.cf st (idx1 (r : ℤ))
  let β : ℕ → ℂ := fun r => Manuscript.D23.cf (torusEval (polyToLaurent1 A_poly) * st) (idx1 (r : ℤ))
  have hβ_eq : β = cprod (polySeq (A_poly.map (Int.castRingHom ℂ))) h_seq :=
    funext fun r => cf_torusEval_polyToLaurent1_mul A_poly st r hst_neg
  have hβ0 : β 0 = 1 := by
    rw [hβ_eq]
    change ∑ r ∈ Finset.range 1, polySeq (A_poly.map (Int.castRingHom ℂ)) r * h_seq (0 - r) = 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, polySeq,
      Polynomial.coeff_map, eq_intCast, hA_poly_c0, Int.cast_one, one_mul]
    exact hst_0
  have hinj_idx1 : Function.Injective (fun r : ℕ => idx1 (r : ℤ)) := fun a b hab => by
    have h1 : (a : ℤ) = (b : ℤ) := congrFun (congrArg ofLex hab) 0
    exact_mod_cast h1
  have hβ_pars := Manuscript.D23.parseval (torusEval (polyToLaurent1 A_poly) * st)
  have hβ_nat_summ : Summable (fun r : ℕ => ‖β r‖ ^ 2) :=
    hβ_pars.summable.comp_injective hinj_idx1
  have hβ_sq_summ : Summable (fun r : ℕ => ‖β (r + 1)‖ ^ 2) :=
    hβ_nat_summ.comp_injective Nat.succ_injective
  have hβ_total_lt : (∫ y : Torus 1, ‖(torusEval (polyToLaurent1 A_poly) * st) y‖ ^ 2) < 104 / 100 := by
    have hpt : ∀ᵐ y : Torus 1,
        ‖(torusEval (polyToLaurent1 A_poly) * st) y‖ ^ 2 ≤
          Real.exp (39 / 1000 : ℝ) * (1 + η_tol * B_err) := by
      filter_upwards [hA_ae, hΦ_dom, hu_nn] with y hyA hyΦ hyu
      have hA_pos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
      have hmul : ‖(torusEval (polyToLaurent1 A_poly) * st) y‖ ^ 2 =
          ‖torusEval A y‖ ^ 2 * ‖st y‖ ^ 2 := by
        rw [mul_apply, norm_mul, mul_pow, hA_poly_norm y]
      rw [hmul]
      have hst_y := hst_norm_sq y
      have hdiff : √(‖torusEval A y‖ ^ 2 + ε) ≤ ‖torusEval A y‖ + η_tol := by
        have := sqrt_sq_add_sub_le (norm_nonneg (torusEval A y)) hε_pos.le
        rw [hsqrt_ε] at this; linarith only [this]
      have hexp_u : ‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y) ≤ 1 := by
        have h1 : Real.exp (-3 * Φ y + 3 * x_fn y) ≤ Real.exp (-3 * fiberLog F y + 3 * x_fn y) :=
          Real.exp_le_exp.mpr (by linarith only [hyΦ])
        have h2 : ‖torusEval A y‖ ^ 3 = Real.exp (3 * Real.log ‖torusEval A y‖) := by
          rw [show (3 : ℝ) * Real.log ‖torusEval A y‖ = Real.log (‖torusEval A y‖ ^ (3 : ℕ)) by
            rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hA_pos 3)]
        calc ‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y)
            ≤ Real.exp (3 * Real.log ‖torusEval A y‖) * Real.exp (-3 * fiberLog F y + 3 * x_fn y) := by
              rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hA_pos.le 3)
          _ = Real.exp (-3 * u_fn y) := by rw [← Real.exp_add]; congr 1; dsimp only [u_fn]; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hyu])
      have hMA_y : ‖torusEval A y‖ ^ 2 ≤ M_A ^ 2 := by
        have h1 : ‖torusEval A y‖ ≤ M_A :=
          (ContinuousMap.norm_coe_le_norm (torusEval A) y).trans (le_add_of_nonneg_right zero_le_one)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hBerr_ge : M_A ^ 2 * C_δ ≤ B_err := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      have hcore : ‖torusEval A y‖ ^ 2 * Real.exp (-2 * w_real y) ≤ 1 + η_tol * B_err := by
        rw [hexp_w_eq y]
        have hstep1 : ‖torusEval A y‖ ^ 2 * (√(‖torusEval A y‖ ^ 2 + ε) * Real.exp (-3 * Φ y + 3 * x_fn y)) ≤
            ‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y) +
              η_tol * (‖torusEval A y‖ ^ 2 * Real.exp (-3 * Φ y + 3 * x_fn y)) := by
          have ha := mul_le_mul_of_nonneg_right hdiff (Real.exp_nonneg (-3 * Φ y + 3 * x_fn y))
          have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg ‖torusEval A y‖)
          have hring : ‖torusEval A y‖ ^ 2 * ((‖torusEval A y‖ + η_tol) * Real.exp (-3 * Φ y + 3 * x_fn y)) =
              ‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y) +
                η_tol * (‖torusEval A y‖ ^ 2 * Real.exp (-3 * Φ y + 3 * x_fn y)) := by ring
          linarith only [hb, hring]
        have hstep2 : ‖torusEval A y‖ ^ 2 * Real.exp (-3 * Φ y + 3 * x_fn y) ≤ B_err :=
          (mul_le_mul hMA_y (hexp_Φ_le y) (Real.exp_nonneg _) (sq_nonneg M_A)).trans hBerr_ge
        have hstep3 : η_tol * (‖torusEval A y‖ ^ 2 * Real.exp (-3 * Φ y + 3 * x_fn y)) ≤ η_tol * B_err :=
          mul_le_mul_of_nonneg_left hstep2 hη_pos.le
        linarith only [hstep1, hexp_u, hstep3]
      calc ‖torusEval A y‖ ^ 2 * ‖st y‖ ^ 2
          ≤ ‖torusEval A y‖ ^ 2 * (Real.exp (39 / 1000 : ℝ) * Real.exp (-2 * w_real y)) :=
            mul_le_mul_of_nonneg_left hst_y (sq_nonneg _)
        _ = Real.exp (39 / 1000 : ℝ) * (‖torusEval A y‖ ^ 2 * Real.exp (-2 * w_real y)) := by ring
        _ ≤ Real.exp (39 / 1000 : ℝ) * (1 + η_tol * B_err) :=
            mul_le_mul_of_nonneg_left hcore (Real.exp_nonneg _)
    have hint_lhs : Integrable (fun y : Torus 1 => ‖(torusEval (polyToLaurent1 A_poly) * st) y‖ ^ 2) volume :=
      ((torusEval (polyToLaurent1 A_poly) * st).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle := MeasureTheory.integral_mono_ae hint_lhs (integrable_const _) hpt
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
    have hη_bd : η_tol ≤ (104 / 100 - Real.exp (39 / 1000)) / (2 * Real.exp (39 / 1000) * B_err) :=
      min_le_left _ _
    have hden_pos : 0 < 2 * Real.exp (39 / 1000 : ℝ) * B_err := by positivity
    have hmul_η : η_tol * (2 * Real.exp (39 / 1000 : ℝ) * B_err) ≤ 104 / 100 - Real.exp (39 / 1000 : ℝ) :=
      (le_div_iff₀ hden_pos).mp hη_bd
    have hstrict : Real.exp (39 / 1000 : ℝ) * (1 + η_tol * B_err) < 104 / 100 := by
      linarith only [hmul_η, hgap1]
    exact hle.trans_lt hstrict
  have hβ_norm : (∑' r : ℕ, ‖β (r + 1)‖ ^ 2) < 4 / 100 := by
    have hle_tot : (∑' r : ℕ, ‖β r‖ ^ 2) ≤ ∫ y : Torus 1, ‖(torusEval (polyToLaurent1 A_poly) * st) y‖ ^ 2 := by
      refine hβ_nat_summ.tsum_le_of_sum_le fun T => ?_
      have h1 : ∑ r ∈ T, ‖β r‖ ^ 2 =
          ∑ m ∈ T.image (fun r : ℕ => idx1 (r : ℤ)),
            ‖Manuscript.D23.cf (torusEval (polyToLaurent1 A_poly) * st) m‖ ^ 2 := by
        dsimp only [β]
        exact (Finset.sum_image (f := fun m => ‖Manuscript.D23.cf (torusEval (polyToLaurent1 A_poly) * st) m‖ ^ 2)
          (fun a _ b _ h => hinj_idx1 h)).symm
      rw [h1]
      exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) hβ_pars
    have hsplit : (∑' r : ℕ, ‖β r‖ ^ 2) = ‖β 0‖ ^ 2 + ∑' r : ℕ, ‖β (r + 1)‖ ^ 2 :=
      hβ_nat_summ.tsum_eq_zero_add
    rw [hβ0, norm_one, one_pow] at hsplit
    linarith only [hle_tot, hsplit, hβ_total_lt]
  refine ⟨β, hβ0, hβ_sq_summ, hβ_norm, ?_⟩
  -- Parseval bound for `R = cprod (cprod β W) (formalQuotZ A_poly S_poly / 2)`: `∑ n ∈ T, ‖R n‖^2 < 85 / 100`.
  intro T W
  let qZ : ℕ → ℤ := formalQuotZ A_poly S_poly
  let R10 : ℕ → ℂ := fun n => Manuscript.D23.cf (torusEval (polyToLaurent1 (W5_poly * S_poly)) * st) (idx1 (n : ℤ))
  have hR10_eq : R10 = cprod (polySeq ((W5_poly * S_poly).map (Int.castRingHom ℂ))) h_seq :=
    funext fun n => cf_torusEval_polyToLaurent1_mul (W5_poly * S_poly) st n hst_neg
  have hR_eq_R10 : ∀ n : ℕ, cprod (cprod β W) (fun r => (qZ r : ℂ) / 2) n = R10 n / 10 := by
    have hW_eq : (fun n => (5 : ℂ) * W n) = polySeq (W5_poly.map (Int.castRingHom ℂ)) := by
      ext n
      dsimp only [W, polySeq, W5_poly]
      rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
      simp only [eq_intCast, Int.cast_sub]
      by_cases h0 : n = 0
      · subst h0
        rw [ite_eq_left rfl, ite_eq_right (by omega : (0 : ℕ) ≠ k), ite_eq_right (by omega : (0 : ℕ) ≠ k)]
        simp
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases hk : n = k
        · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ite_eq_right hk, ite_eq_right hk]; simp
    have h10 : (fun n => (10 : ℂ) * cprod (cprod β W) (fun r => (qZ r : ℂ) / 2) n) = R10 := by
      have ha0 : polySeq (A_poly.map (Int.castRingHom ℂ)) 0 ≠ 0 := by simp [polySeq, hA_poly_c0]
      apply cprod_left_cancel ha0
      have hlhs_simp : (fun n => (10 : ℂ) * cprod (cprod β W) (fun r => (qZ r : ℂ) / 2) n) =
          cprod (cprod β (polySeq (W5_poly.map (Int.castRingHom ℂ)))) (fun r => (qZ r : ℂ)) := by
        rw [← hW_eq]
        ext n
        dsimp only [cprod]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h2 : ∑ i ∈ Finset.range (r + 1), β i * ((5 : ℂ) * W (r - i)) =
            (5 : ℂ) * ∑ i ∈ Finset.range (r + 1), β i * W (r - i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2]; ring
      rw [hlhs_simp, hβ_eq, hR10_eq]
      calc cprod (polySeq (A_poly.map (Int.castRingHom ℂ)))
            (cprod (cprod (cprod (polySeq (A_poly.map (Int.castRingHom ℂ))) h_seq)
              (polySeq (W5_poly.map (Int.castRingHom ℂ)))) (fun r => (qZ r : ℂ)))
          = cprod (cprod (polySeq (A_poly.map (Int.castRingHom ℂ))) h_seq)
              (cprod (polySeq (W5_poly.map (Int.castRingHom ℂ)))
                (cprod (polySeq (A_poly.map (Int.castRingHom ℂ))) (fun r => (qZ r : ℂ)))) := by
            rw [cprod_assoc, cprod_comm (polySeq (A_poly.map (Int.castRingHom ℂ))),
              cprod_assoc, cprod_assoc, ← cprod_assoc (polySeq (A_poly.map (Int.castRingHom ℂ))),
              cprod_assoc (polySeq (W5_poly.map (Int.castRingHom ℂ))),
              cprod_comm (fun r => (qZ r : ℂ))]
        _ = cprod (cprod (polySeq (A_poly.map (Int.castRingHom ℂ))) h_seq)
              (polySeq ((W5_poly * S_poly).map (Int.castRingHom ℂ))) := by
            rw [formalQuotZ_cprod hA_poly_c0, cprod_polySeq_mul, Polynomial.map_mul]
        _ = cprod (polySeq (A_poly.map (Int.castRingHom ℂ)))
              (cprod (polySeq ((W5_poly * S_poly).map (Int.castRingHom ℂ))) h_seq) := by
            rw [cprod_assoc, cprod_comm h_seq]
    intro n
    have hn : (10 : ℂ) * cprod (cprod β W) (fun r => (qZ r : ℂ) / 2) n = R10 n := congrFun h10 n
    rw [← hn]; field_simp
  have hR10_pars := Manuscript.D23.parseval (torusEval (polyToLaurent1 (W5_poly * S_poly)) * st)
  have hsum_le : ∑ n ∈ T, ‖cprod (cprod β W) (fun r => (qZ r : ℂ) / 2) n‖ ^ 2 ≤
      (1 / 100 : ℝ) * ∫ y : Torus 1, ‖(torusEval (polyToLaurent1 (W5_poly * S_poly)) * st) y‖ ^ 2 := by
    have h1 : ∑ n ∈ T, ‖cprod (cprod β W) (fun r => (qZ r : ℂ) / 2) n‖ ^ 2 =
        (1 / 100 : ℝ) * ∑ m ∈ T.image (fun r : ℕ => idx1 (r : ℤ)),
          ‖Manuscript.D23.cf (torusEval (polyToLaurent1 (W5_poly * S_poly)) * st) m‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => hinj_idx1 h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hR_eq_R10 n, norm_div, Complex.norm_ofNat, div_pow]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ => sq_nonneg _) hR10_pars) (by norm_num)
  have hpt_WS : ∀ᵐ y : Torus 1,
      (1 / 100 : ℝ) * ‖(torusEval (polyToLaurent1 (W5_poly * S_poly)) * st) y‖ ^ 2 ≤
        Real.exp (39 / 1000 : ℝ) * (128 * (49 / 100) * u_fn y + η_tol * B_err) := by
    filter_upwards [hA_ae, hd_ae, hΦ_dom, hu_nn] with y hyA hyd hyΦ hyu
    have hA_ne : torusEval A y ≠ 0 := norm_ne_zero_iff.mp hyA
    have hA_pos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr hA_ne
    have hd_ne : torusEval d_laur y ≠ 0 := norm_ne_zero_iff.mp hyd
    set P := fiberPoly F y
    set Q := fiberPoly G y
    have hP0 : P.coeff 0 ≠ 0 := by rwa [fiberPoly_coeff hF_nn y 0]
    have hPQ_lt : ∀ i < j, P.coeff i = Q.coeff i := fun i hi => by
      rw [fiberPoly_coeff hF_nn y i, fiberPoly_coeff hG_nn y i, heq_lt i hi]
    have hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖ := fun z hz =>
      fiberPoly_eval_norm_eq hF_nn hG_nn hnorm_eq y hz
    have hd_poly : P.coeff j - Q.coeff j = P.coeff 0 * torusEval d_laur y := by
      rw [fiberPoly_coeff hF_nn y j, fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
      have h1 : torusEval (layer F j) y - torusEval (layer G j) y = torusEval (layer F j - layer G j) y := by
        rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_sub]
      rw [h1, hD_eq, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply, mul_comm]
    have hinter_poly : ∀ i, 1 ≤ i → i < j →
        P.coeff (j + i) - Q.coeff (j + i) - torusEval d_laur y * Q.coeff i = 0 := by
      intro i hi1 hij
      rw [fiberPoly_coeff hF_nn y (j + i), fiberPoly_coeff hG_nn y (j + i), fiberPoly_coeff hG_nn y i]
      have hev := congrArg (fun L => torusEval L y) (hinter i hi1 hij)
      simp only [← evalHom_apply, map_sub, map_mul, map_zero] at hev
      simpa only [evalHom_apply] using hev
    let B_val : ℂ := torusEval R_2j y / torusEval A y - (torusEval d_laur y) ^ 2 / 2
    have hB_poly : P.coeff (2 * j) - Q.coeff (2 * j) - torusEval d_laur y * Q.coeff j =
        P.coeff 0 * (B_val + (torusEval d_laur y) ^ 2 / 2) := by
      rw [fiberPoly_coeff hF_nn y (2 * j), fiberPoly_coeff hG_nn y (2 * j),
        fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
      dsimp only [B_val]
      rw [sub_add_cancel, mul_div_cancel₀ _ hA_ne]
      dsimp only [R_2j]
      simp only [← evalHom_apply, map_sub, map_mul]
    have hsoft := fiber_second_coeff_soft_bound hj hP0 hPQ_lt hPQ_norm hd_poly hd_ne
      (hp_le_half y) hinter_poly hB_poly
    have hP0_eq : ‖P.coeff 0‖ = ‖torusEval A y‖ := by rw [fiberPoly_coeff hF_nn y 0]
    have hu_match : Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖ -
        Real.arsinh (‖torusEval d_laur y‖ / 4) = u_fn y := by
      dsimp only [u_fn, fiberLog, x_fn, p_fn]; rw [hP0_eq]
    dsimp only at hsoft
    rw [hu_match] at hsoft
    have hS_norm : ‖torusEval (polyToLaurent1 S_poly) y‖ / 2 = ‖torusEval A y‖ * ‖B_val‖ := by
      have hS1 : ‖torusEval (polyToLaurent1 S_poly) y‖ = ‖torusEval S_laur y‖ := by
        rw [hS_laur_shift, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply,
          torusEval_single, norm_mul, norm_mul, Int.cast_one, norm_one, char_norm, one_mul, one_mul]
      rw [hS1]
      have hd_fac : torusEval d_laur y =
          ((s₁ : ℂ) * charF (idx1 a₁) y) * (1 + torusEval X_laur y) := by
        have h1 : d_laur = AddMonoidAlgebra.single (idx1 a₁) s₁ * (1 + X_laur) := by
          dsimp only [d_laur, X_laur]
          rw [mul_add, mul_one, AddMonoidAlgebra.single_mul_single]
          have hidx : idx1 a₁ + idx1 (k : ℤ) = idx1 a₂ := by
            apply ofLex.injective; ext i; fin_cases i
            change ofLex (idx1 a₁) 0 + ofLex (idx1 (k : ℤ)) 0 = ofLex (idx1 a₂) 0
            rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; omega
          have hc : s₁ * ε_X = s₂ := by rw [hε_def, ← mul_assoc, hs1_sq, one_mul]
          rw [hidx, hc]
        rw [h1, ← evalHom_apply, map_mul, map_add, map_one, evalHom_apply, evalHom_apply,
          torusEval_single]
      have hS_ev : torusEval S_laur y =
          ((sA : ℂ) * charF (idx1 (-2 * a₁ - v_min)) y) * (2 * torusEval A y * B_val) := by
        dsimp only [S_laur]
        rw [hA_poly_laur]
        simp only [← evalHom_apply, zsmul_eq_mul, map_sub, map_mul, map_pow, map_add, map_one, map_intCast]
        simp only [evalHom_apply, torusEval_single]
        have hch_split : charF (idx1 (-v_min)) y =
            charF (idx1 (-2 * a₁ - v_min)) y * (charF (idx1 a₁) y) ^ 2 := by
          have hidx : idx1 (-v_min) = idx1 (-2 * a₁ - v_min) + (idx1 a₁ + idx1 a₁) := by
            apply ofLex.injective; ext i; fin_cases i
            change ofLex (idx1 (-v_min)) 0 = ofLex (idx1 (-2 * a₁ - v_min)) 0 + (ofLex (idx1 a₁) 0 + ofLex (idx1 a₁) 0)
            rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; ring
          rw [sq, ← char_add, ← char_add, hidx]
        have hs1C : (s₁ : ℂ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hs1_sq
        have hd2 : (torusEval d_laur y) ^ 2 = (charF (idx1 a₁) y) ^ 2 * (1 + torusEval X_laur y) ^ 2 := by
          rw [hd_fac, mul_pow, mul_pow, hs1C, one_mul]
        have hR2j : torusEval R_2j y = torusEval A y * (B_val + (torusEval d_laur y) ^ 2 / 2) := by
          dsimp only [B_val]; rw [sub_add_cancel, mul_div_cancel₀ _ hA_ne]
        rw [hch_split, hR2j, hd2]; push_cast; ring
      rw [hS_ev, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, char_norm,
        Complex.norm_ofNat]
      have hsAn : |(sA : ℝ)| = 1 := by exact_mod_cast hsA
      rw [hsAn, one_mul, one_mul]; ring
    have hmul_WS : (1 / 100 : ℝ) * ‖(torusEval (polyToLaurent1 (W5_poly * S_poly)) * st) y‖ ^ 2 =
        (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) * ‖st y‖ ^ 2 := by
      rw [mul_apply, norm_mul, mul_pow]; ring
    have hWS_fac : ‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100 =
        (‖torusEval (polyToLaurent1 W5_poly) y‖ ^ 2 / 25) * (‖torusEval (polyToLaurent1 S_poly) y‖ / 2) ^ 2 := by
      rw [polyToLaurent1_mul, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply, norm_mul, mul_pow]
      ring
    have hdiff : √(‖torusEval A y‖ ^ 2 + ε) ≤ ‖torusEval A y‖ + η_tol := by
      have := sqrt_sq_add_sub_le (norm_nonneg (torusEval A y)) hε_pos.le
      rw [hsqrt_ε] at this; linarith only [this]
    have hmain_term : (‖torusEval (polyToLaurent1 W5_poly) y‖ ^ 2 / 25) *
        (‖torusEval (polyToLaurent1 S_poly) y‖ / 2) ^ 2 *
        (‖torusEval A y‖ * Real.exp (-3 * Φ y + 3 * x_fn y)) ≤
        128 * (49 / 100) * u_fn y := by
      rw [hW5_norm_sq y, hS_norm, mul_pow]
      have h1 : Real.exp (-3 * Φ y + 3 * x_fn y) ≤ Real.exp (-3 * fiberLog F y + 3 * x_fn y) :=
        Real.exp_le_exp.mpr (by linarith only [hyΦ])
      have h2 : ‖torusEval A y‖ ^ 3 = Real.exp (3 * Real.log ‖torusEval A y‖) := by
        rw [show (3 : ℝ) * Real.log ‖torusEval A y‖ = Real.log (‖torusEval A y‖ ^ (3 : ℕ)) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hA_pos 3)]
      have h3 : ‖torusEval A y‖ ^ 2 * ‖B_val‖ ^ 2 * (‖torusEval A y‖ * Real.exp (-3 * Φ y + 3 * x_fn y)) ≤
          ‖B_val‖ ^ 2 * Real.exp (-3 * u_fn y) := by
        have ha : ‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y) ≤ Real.exp (-3 * u_fn y) := by
          calc ‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y)
              ≤ Real.exp (3 * Real.log ‖torusEval A y‖) * Real.exp (-3 * fiberLog F y + 3 * x_fn y) := by
                rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hA_pos.le 3)
            _ = Real.exp (-3 * u_fn y) := by rw [← Real.exp_add]; congr 1; dsimp only [u_fn]; ring
        have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg ‖B_val‖)
        have hring : ‖torusEval A y‖ ^ 2 * ‖B_val‖ ^ 2 * (‖torusEval A y‖ * Real.exp (-3 * Φ y + 3 * x_fn y)) =
            ‖B_val‖ ^ 2 * (‖torusEval A y‖ ^ 3 * Real.exp (-3 * Φ y + 3 * x_fn y)) := by ring
        linarith only [hb, hring]
      have hp0 : 0 ≤ p_fn y := div_nonneg (norm_nonneg _) (by norm_num)
      have hp12 : p_fn y ≤ 1 / 2 := hp_le_half y
      have h4 : (36 / 25 - 16 / 5 * (p_fn y) ^ 2) ≥ 0 := by nlinarith only [hp0, hp12]
      have h5 : (p_fn y * (√(1 + (p_fn y) ^ 2)) ^ 3 + 1 / 54) * (36 / 25 - 16 / 5 * (p_fn y) ^ 2) ≤ 49 / 100 := by
        have hcub := cosh_cube_le hp0 hp12
        have hwt := weight_poly_lt_49 hp0 hp12
        have hle1 : p_fn y * (√(1 + (p_fn y) ^ 2)) ^ 3 + 1 / 54 ≤
            p_fn y * (1 + (8 / 5 : ℝ) * (p_fn y) ^ 2) + 1 / 54 := by nlinarith only [hp0, hcub]
        exact (mul_le_mul_of_nonneg_right hle1 h4).trans hwt.le
      have h6 : (36 / 25 - 16 / 5 * (p_fn y) ^ 2) * (‖B_val‖ ^ 2 * Real.exp (-3 * u_fn y)) ≤
          128 * (49 / 100) * u_fn y := by
        calc (36 / 25 - 16 / 5 * (p_fn y) ^ 2) * (‖B_val‖ ^ 2 * Real.exp (-3 * u_fn y))
            ≤ (36 / 25 - 16 / 5 * (p_fn y) ^ 2) *
                (128 * u_fn y * (p_fn y * (√(1 + (p_fn y) ^ 2)) ^ 3 + 1 / 54)) :=
              mul_le_mul_of_nonneg_left hsoft h4
          _ = 128 * u_fn y * ((p_fn y * (√(1 + (p_fn y) ^ 2)) ^ 3 + 1 / 54) *
                (36 / 25 - 16 / 5 * (p_fn y) ^ 2)) := by ring
          _ ≤ 128 * u_fn y * (49 / 100) := mul_le_mul_of_nonneg_left h5 (by linarith only [hyu])
          _ = 128 * (49 / 100) * u_fn y := by ring
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h3 h4).trans h6
    have herr_term : (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
        Real.exp (-3 * Φ y + 3 * x_fn y) ≤ B_err := by
      have h1 : ‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 ≤ M_WS ^ 2 := by
        have ha : ‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ≤ M_WS :=
          (ContinuousMap.norm_coe_le_norm _ y).trans (le_add_of_nonneg_right zero_le_one)
        exact pow_le_pow_left₀ (norm_nonneg _) ha 2
      have h2 : ‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100 ≤ M_WS ^ 2 / 100 := by
        linarith only [h1]
      exact (mul_le_mul h2 (hexp_Φ_le y) (Real.exp_nonneg _) (by positivity)).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    rw [hmul_WS]
    calc (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) * ‖st y‖ ^ 2
        ≤ (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
            (Real.exp (39 / 1000 : ℝ) * Real.exp (-2 * w_real y)) :=
          mul_le_mul_of_nonneg_left (hst_norm_sq y) (by positivity)
      _ = Real.exp (39 / 1000 : ℝ) * ((‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
            (√(‖torusEval A y‖ ^ 2 + ε) * Real.exp (-3 * Φ y + 3 * x_fn y))) := by
          rw [hexp_w_eq y]; ring
      _ ≤ Real.exp (39 / 1000 : ℝ) * (128 * (49 / 100) * u_fn y + η_tol * B_err) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          have hstep1 : (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
              (√(‖torusEval A y‖ ^ 2 + ε) * Real.exp (-3 * Φ y + 3 * x_fn y)) ≤
              (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
                (‖torusEval A y‖ * Real.exp (-3 * Φ y + 3 * x_fn y)) +
              η_tol * ((‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
                Real.exp (-3 * Φ y + 3 * x_fn y)) := by
            have ha := mul_le_mul_of_nonneg_right hdiff (Real.exp_nonneg (-3 * Φ y + 3 * x_fn y))
            have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ ‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100 by positivity)
            have hring : (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
                  ((‖torusEval A y‖ + η_tol) * Real.exp (-3 * Φ y + 3 * x_fn y)) =
                (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
                  (‖torusEval A y‖ * Real.exp (-3 * Φ y + 3 * x_fn y)) +
                η_tol * ((‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
                  Real.exp (-3 * Φ y + 3 * x_fn y)) := by ring
            linarith only [hb, hring]
          have hmain' : (‖torusEval (polyToLaurent1 (W5_poly * S_poly)) y‖ ^ 2 / 100) *
              (‖torusEval A y‖ * Real.exp (-3 * Φ y + 3 * x_fn y)) ≤ 128 * (49 / 100) * u_fn y := by
            rw [hWS_fac]; exact hmain_term
          have hstep2 := mul_le_mul_of_nonneg_left herr_term hη_pos.le
          linarith only [hstep1, hmain', hstep2]
  have hint_WS : Integrable (fun y : Torus 1 =>
      (1 / 100 : ℝ) * ‖(torusEval (polyToLaurent1 (W5_poly * S_poly)) * st) y‖ ^ 2) volume :=
    (continuous_const.mul ((torusEval (polyToLaurent1 (W5_poly * S_poly)) * st).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun y : Torus 1 =>
      Real.exp (39 / 1000 : ℝ) * (128 * (49 / 100) * u_fn y + η_tol * B_err)) volume :=
    ((hu_int.const_mul _).add (integrable_const _)).const_mul _
  have hint_mono := MeasureTheory.integral_mono_ae hint_WS hint_rhs hpt_WS
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (hu_int.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul] at hint_mono
  have hη_bd2 : η_tol ≤
      (85 / 100 - Real.exp (39 / 1000) * (128 * (13 / 1000) * (49 / 100))) /
        (2 * Real.exp (39 / 1000) * B_err) := min_le_right _ _
  have hden_pos : 0 < 2 * Real.exp (39 / 1000 : ℝ) * B_err := by positivity
  have hmul_η2 : η_tol * (2 * Real.exp (39 / 1000 : ℝ) * B_err) ≤
      85 / 100 - Real.exp (39 / 1000 : ℝ) * (128 * (13 / 1000) * (49 / 100)) :=
    (le_div_iff₀ hden_pos).mp hη_bd2
  have hΔ_part : Real.exp (39 / 1000 : ℝ) * (128 * (49 / 100) * Δ) ≤
      Real.exp (39 / 1000 : ℝ) * (128 * (13 / 1000) * (49 / 100)) := by
    have ha := mul_le_mul_of_nonneg_left hΔ_lt.le (show 0 ≤ Real.exp (39 / 1000 : ℝ) * (128 * (49 / 100)) by positivity)
    linarith only [ha]
  have hfinal : Real.exp (39 / 1000 : ℝ) * (128 * (49 / 100) * Δ + η_tol * B_err) < 85 / 100 := by
    linarith only [hΔ_part, hmul_η2, hgap2]
  exact hsum_le.trans_lt (hint_mono.trans_lt hfinal)

/-- 1-variable discrete coefficient test (`first_limit_second.tex` Section 5.1):
for matched `F, G : Laurent (Index 2)` with `logMeasure F < 32315 / 100000`,
unit extreme coefficient of `A = layer F 0`, binomial first difference `d = s₁ z^{a₁} + s₂ z^{a₂}`
(`a₁ < a₂`), and vanished intermediate layers `j + 1, ..., 2j - 1`, there exist `ε, η ∈ {±1}`
such that `2 • (F_{2j} - G_{2j} - d G_j) = (d^2 + ε z^{2 a₁} + η z^{2 a₂}) * A`. -/
theorem discrete_test_1d {j : ℕ} (hj : 1 ≤ j)
    {F G : Laurent (Index 2)}
    (hF0 : F ≠ 0)
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus 2, ‖torusEval F x‖ = ‖torusEval G x‖)
    (hlog_strict : logMeasure F < (32315 : ℝ) / 100000)
    (hA0 : layer F 0 ≠ 0)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    {v_min : ℤ} (hv_min_le : ∀ u ∈ (layer F 0).coeff.support, v_min ≤ ofLex u 0)
    (hv_min_abs : |(layer F 0).coeff (idx1 v_min)| = 1)
    {a₁ a₂ : ℤ} {s₁ s₂ : ℤ}
    (ha12 : a₁ < a₂) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1)
    (hD_eq : layer F j - layer G j =
      (AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) * layer F 0)
    (hinter : ∀ k, 1 ≤ k → k < j →
      layer F (j + k) - layer G (j + k) -
        (AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) * layer G k = 0) :
    ∃ ε η : ℤ, |ε| = 1 ∧ |η| = 1 ∧
      (2 : ℤ) • (layer F (2 * j) - layer G (2 * j) -
        (AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) * layer G j) =
      ((AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂) ^ 2 +
        AddMonoidAlgebra.single (idx1 (2 * a₁)) ε + AddMonoidAlgebra.single (idx1 (2 * a₂)) η) * layer F 0 := by
  set A := layer F 0
  set d_laur : Laurent (Index 1) :=
    AddMonoidAlgebra.single (idx1 a₁) s₁ + AddMonoidAlgebra.single (idx1 a₂) s₂
  set R_2j : Laurent (Index 1) := layer F (2 * j) - layer G (2 * j) - d_laur * layer G j
  set k : ℕ := (a₂ - a₁).toNat
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hk_eq : (k : ℤ) = a₂ - a₁ := Int.toNat_of_nonneg (by omega)
  set ε_X : ℤ := s₁ * s₂
  have hε_X : |ε_X| = 1 := by dsimp only [ε_X]; rw [abs_mul, hs₁, hs₂, mul_one]
  set sA : ℤ := A.coeff (idx1 v_min)
  have hsA_sq : sA * sA = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hv_min_abs with h | h <;> simp [h]
  have hs1_sq : s₁ * s₁ = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₁ with h | h <;> simp [h]
  -- Normalize `A` to `A_poly : ℤ[X]` with `A_poly.coeff 0 = 1`.
  let A_poly : ℤ[X] :=
    ∑ u ∈ A.coeff.support, Polynomial.C (sA * A.coeff u) * Polynomial.X ^ (ofLex u 0 - v_min).toNat
  have hA_poly_laur : polyToLaurent1 A_poly = AddMonoidAlgebra.single (idx1 (-v_min)) sA * A := by
    ext u
    have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
    rw [hu_eq]
    dsimp only [A_poly]
    set n := ofLex u 0
    have hcoeff_single : (AddMonoidAlgebra.single (idx1 (-v_min)) sA * A).coeff (idx1 n) =
        sA * A.coeff (idx1 (n + v_min)) := by
      rw [single_mul_coeff]
      congr 2; apply ofLex.injective; ext i; fin_cases i
      change ofLex (idx1 n) 0 - ofLex (idx1 (-v_min)) 0 = ofLex (idx1 (n + v_min)) 0
      rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; ring
    rw [hcoeff_single]
    by_cases hn : 0 ≤ n
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
      rw [hm, polyToLaurent1_coeff_nat, Polynomial.finsetSum_coeff]
      by_cases hmem : idx1 ((m : ℤ) + v_min) ∈ A.coeff.support
      · rw [Finset.sum_eq_single (idx1 ((m : ℤ) + v_min))]
        · rw [Polynomial.coeff_C_mul_X_pow]
          have hidx : (ofLex (idx1 ((m : ℤ) + v_min)) 0 - v_min).toNat = m := by
            rw [ofLex_idx1]; omega
          rw [hidx, ite_eq_left rfl]
        · intro w hw hne
          rw [Polynomial.coeff_C_mul_X_pow]
          have hge := hv_min_le w hw
          have hne_m : (ofLex w 0 - v_min).toNat ≠ m := by
            intro heq; apply hne; apply ofLex.injective; ext i; fin_cases i
            change ofLex w 0 = ofLex (idx1 ((m : ℤ) + v_min)) 0; rw [ofLex_idx1]; omega
          exact ite_eq_right (Ne.symm hne_m)
        · intro h; exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
        refine Finset.sum_eq_zero fun w hw => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        have hge := hv_min_le w hw
        have hne_m : (ofLex w 0 - v_min).toNat ≠ m := by
          intro heq; apply hmem
          have hw_eq : w = idx1 ((m : ℤ) + v_min) := by
            apply ofLex.injective; ext i; fin_cases i
            change ofLex w 0 = ofLex (idx1 ((m : ℤ) + v_min)) 0; rw [ofLex_idx1]; omega
          rwa [← hw_eq]
        exact ite_eq_right (Ne.symm hne_m)
    · rw [polyToLaurent1_coeff_neg _ _ (by omega)]
      have hnot : idx1 (n + v_min) ∉ A.coeff.support := fun hmem => by
        have hge := hv_min_le _ hmem
        rw [ofLex_idx1] at hge; omega
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  have hA_poly_c0 : A_poly.coeff 0 = 1 := by
    have h1 := congrArg (fun R : Laurent (Index 1) => R.coeff (idx1 (0 : ℕ))) hA_poly_laur
    rw [polyToLaurent1_coeff_nat, single_mul_coeff] at h1
    have hsub : idx1 ((0 : ℕ) : ℤ) - idx1 (-v_min) = idx1 v_min := by
      apply ofLex.injective; ext i; fin_cases i
      change ofLex (idx1 ((0 : ℕ) : ℤ)) 0 - ofLex (idx1 (-v_min)) 0 = ofLex (idx1 v_min) 0
      rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; ring
    rw [hsub] at h1
    exact h1.trans hsA_sq
  -- Construct `S_laur`, shift by `N` into `S_poly, T_poly : ℤ[X]`, and prove parity of `qZ = formalQuotZ A_poly S_poly`.
  let X_laur : Laurent (Index 1) := AddMonoidAlgebra.single (idx1 (k : ℤ)) ε_X
  let U_laur : Laurent (Index 1) :=
    AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA * R_2j -
      polyToLaurent1 A_poly * X_laur
  let S_laur : Laurent (Index 1) :=
    (2 : ℤ) • U_laur - polyToLaurent1 A_poly * (1 + AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) (1 : ℤ))
  have hS_laur_eq : S_laur =
      (2 : ℤ) • (AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA * R_2j) -
        polyToLaurent1 A_poly * (1 + X_laur) ^ 2 := by
    have hX_sq : X_laur * X_laur = AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) (1 : ℤ) := by
      dsimp only [X_laur]
      rw [AddMonoidAlgebra.single_mul_single]
      have h1 : idx1 (k : ℤ) + idx1 (k : ℤ) = idx1 ((2 * k : ℕ) : ℤ) := by
        apply ofLex.injective; ext i; fin_cases i
        change ofLex (idx1 (k : ℤ)) 0 + ofLex (idx1 (k : ℤ)) 0 = ofLex (idx1 ((2 * k : ℕ) : ℤ)) 0
        rw [ofLex_idx1, ofLex_idx1]; push_cast; ring
      have h2 : ε_X * ε_X = 1 := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε_X with h | h <;> simp [h]
      rw [h1, h2]
    have h1X2 : (1 + X_laur) ^ 2 =
        (1 + AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) (1 : ℤ)) + (2 : ℤ) • X_laur := by
      rw [sq, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hX_sq, two_zsmul]; abel
    dsimp only [S_laur, U_laur]
    rw [h1X2, mul_add, smul_sub, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    ring
  let N : ℕ := max (U_laur.coeff.support.sup fun u => (-ofLex u 0).toNat)
    (S_laur.coeff.support.sup fun u => (-ofLex u 0).toNat)
  have hU_ge : ∀ u ∈ U_laur.coeff.support, 0 ≤ ofLex u 0 + (N : ℤ) := fun u hu => by
    have h1 : (-ofLex u 0).toNat ≤ U_laur.coeff.support.sup fun v => (-ofLex v 0).toNat :=
      Finset.le_sup (f := fun v => (-ofLex v 0).toNat) hu
    have h2 : (-ofLex u 0).toNat ≤ N := h1.trans (le_max_left _ _)
    omega
  have hS_ge : ∀ u ∈ S_laur.coeff.support, 0 ≤ ofLex u 0 + (N : ℤ) := fun u hu => by
    have h1 : (-ofLex u 0).toNat ≤ S_laur.coeff.support.sup fun v => (-ofLex v 0).toNat :=
      Finset.le_sup (f := fun v => (-ofLex v 0).toNat) hu
    have h2 : (-ofLex u 0).toNat ≤ N := h1.trans (le_max_right _ _)
    omega
  let T_poly : ℤ[X] :=
    ∑ u ∈ U_laur.coeff.support, Polynomial.C (U_laur.coeff u) * Polynomial.X ^ (ofLex u 0 + (N : ℤ)).toNat
  let S_poly : ℤ[X] :=
    ∑ u ∈ S_laur.coeff.support, Polynomial.C (S_laur.coeff u) * Polynomial.X ^ (ofLex u 0 + (N : ℤ)).toNat
  have hshift_laur : ∀ (L : Laurent (Index 1)) (hL : ∀ u ∈ L.coeff.support, 0 ≤ ofLex u 0 + (N : ℤ)),
      polyToLaurent1 (∑ u ∈ L.coeff.support, Polynomial.C (L.coeff u) * Polynomial.X ^ (ofLex u 0 + (N : ℤ)).toNat) =
        AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 * L := by
    intro L hL
    ext u
    have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
    rw [hu_eq]
    set n := ofLex u 0
    rw [single_mul_coeff, one_mul]
    have hsub : idx1 n - idx1 (N : ℤ) = idx1 (n - (N : ℤ)) := by
      apply ofLex.injective; ext i; fin_cases i
      change ofLex (idx1 n) 0 - ofLex (idx1 (N : ℤ)) 0 = ofLex (idx1 (n - (N : ℤ))) 0
      rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]
    rw [hsub]
    by_cases hn : 0 ≤ n
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
      rw [hm, polyToLaurent1_coeff_nat, Polynomial.finsetSum_coeff]
      by_cases hmem : idx1 ((m : ℤ) - (N : ℤ)) ∈ L.coeff.support
      · rw [Finset.sum_eq_single (idx1 ((m : ℤ) - (N : ℤ)))]
        · rw [Polynomial.coeff_C_mul_X_pow]
          have hidx : (ofLex (idx1 ((m : ℤ) - (N : ℤ))) 0 + (N : ℤ)).toNat = m := by
            rw [ofLex_idx1]; omega
          rw [hidx, ite_eq_left rfl]
        · intro w hw hne
          rw [Polynomial.coeff_C_mul_X_pow]
          have hge := hL w hw
          have hne_m : (ofLex w 0 + (N : ℤ)).toNat ≠ m := by
            intro heq; apply hne; apply ofLex.injective; ext i; fin_cases i
            change ofLex w 0 = ofLex (idx1 ((m : ℤ) - (N : ℤ))) 0; rw [ofLex_idx1]; omega
          exact ite_eq_right (Ne.symm hne_m)
        · intro h; exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun w hw => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        have hge := hL w hw
        have hne_m : (ofLex w 0 + (N : ℤ)).toNat ≠ m := by
          intro heq; apply hmem
          have hw_eq : w = idx1 ((m : ℤ) - (N : ℤ)) := by
            apply ofLex.injective; ext i; fin_cases i
            change ofLex w 0 = ofLex (idx1 ((m : ℤ) - (N : ℤ))) 0; rw [ofLex_idx1]; omega
          rwa [← hw_eq]
        exact ite_eq_right (Ne.symm hne_m)
    · rw [polyToLaurent1_coeff_neg _ _ (by omega)]
      have hnot : idx1 (n - (N : ℤ)) ∉ L.coeff.support := fun hmem => by
        have hge := hL _ hmem
        rw [ofLex_idx1] at hge; omega
      exact (Finsupp.notMem_support_iff.mp hnot).symm
  have hT_laur : polyToLaurent1 T_poly = AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 * U_laur :=
    hshift_laur U_laur hU_ge
  have hS_laur_shift : polyToLaurent1 S_poly = AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 * S_laur :=
    hshift_laur S_laur hS_ge
  -- `S_poly = 2 * T_poly - A_poly * (X ^ N + X ^ (N + 2 * k))`.
  have hS_poly_eq : S_poly =
      Polynomial.C 2 * T_poly - A_poly * (Polynomial.X ^ N + Polynomial.X ^ (N + 2 * k)) := by
    have hlaur_eq : polyToLaurent1 S_poly =
        polyToLaurent1 (Polynomial.C 2 * T_poly - A_poly * (Polynomial.X ^ N + Polynomial.X ^ (N + 2 * k))) := by
      have hX_poly : polyToLaurent1 (Polynomial.X ^ N + Polynomial.X ^ (N + 2 * k)) =
          AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 *
            (1 + AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) (1 : ℤ)) := by
        ext u
        have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
        rw [hu_eq, mul_add, mul_one, AddMonoidAlgebra.single_mul_single, one_mul]
        have hadd_idx : idx1 (N : ℤ) + idx1 ((2 * k : ℕ) : ℤ) = idx1 (((N + 2 * k : ℕ) : ℤ)) := by
          apply ofLex.injective; ext i; fin_cases i
          change ofLex (idx1 (N : ℤ)) 0 + ofLex (idx1 ((2 * k : ℕ) : ℤ)) 0 = ofLex (idx1 ((N + 2 * k : ℕ) : ℤ)) 0
          rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; omega
        rw [hadd_idx]
        set n := ofLex u 0
        change _ = (Finsupp.single (idx1 (N : ℤ)) (1 : ℤ) +
          Finsupp.single (idx1 ((N + 2 * k : ℕ) : ℤ)) (1 : ℤ)) (idx1 n)
        rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hn : 0 ≤ n
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
          rw [hm, polyToLaurent1_coeff_nat, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
          have h1 : (idx1 (m : ℤ) = idx1 (N : ℤ)) ↔ m = N := by
            constructor
            · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
            · intro h; rw [h]
          have h2 : (idx1 (m : ℤ) = idx1 ((N + 2 * k : ℕ) : ℤ)) ↔ m = N + 2 * k := by
            constructor
            · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
            · intro h; rw [h]
          simp only [h1, h2]
        · rw [polyToLaurent1_coeff_neg _ _ (by omega)]
          have hne1 : idx1 n ≠ idx1 (N : ℤ) := fun h => by
            have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          have hne2 : idx1 n ≠ idx1 ((N + 2 * k : ℕ) : ℤ) := fun h => by
            have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
      have hpoly_sub : ∀ P Q : ℤ[X], polyToLaurent1 (P - Q) = polyToLaurent1 P - polyToLaurent1 Q := by
        intro P Q; ext u
        have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
        rw [hu_eq]
        change _ = (polyToLaurent1 P).coeff _ - (polyToLaurent1 Q).coeff _
        by_cases hn : 0 ≤ ofLex u 0
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, ofLex u 0 = (m : ℤ) := ⟨(ofLex u 0).toNat, (Int.toNat_of_nonneg hn).symm⟩
          rw [hm, polyToLaurent1_coeff_nat, polyToLaurent1_coeff_nat, polyToLaurent1_coeff_nat,
            Polynomial.coeff_sub]
        · rw [polyToLaurent1_coeff_neg _ _ (by omega), polyToLaurent1_coeff_neg _ _ (by omega),
            polyToLaurent1_coeff_neg _ _ (by omega), sub_zero]
      have hpoly_C2 : polyToLaurent1 (Polynomial.C 2 * T_poly) = (2 : ℤ) • polyToLaurent1 T_poly := by
        ext u
        have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
        rw [hu_eq]
        change _ = 2 * (polyToLaurent1 T_poly).coeff _
        by_cases hn : 0 ≤ ofLex u 0
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, ofLex u 0 = (m : ℤ) := ⟨(ofLex u 0).toNat, (Int.toNat_of_nonneg hn).symm⟩
          rw [hm, polyToLaurent1_coeff_nat, polyToLaurent1_coeff_nat, Polynomial.coeff_C_mul]
        · rw [polyToLaurent1_coeff_neg _ _ (by omega), polyToLaurent1_coeff_neg _ _ (by omega), mul_zero]
      rw [hpoly_sub, hpoly_C2, polyToLaurent1_mul, hX_poly, hT_laur, hS_laur_shift]
      dsimp only [S_laur]
      rw [mul_sub, mul_smul_comm, mul_left_comm (AddMonoidAlgebra.single (idx1 (N : ℤ)) 1)]
    ext m
    have hm := congrArg (fun R : Laurent (Index 1) => R.coeff (idx1 (m : ℤ))) hlaur_eq
    rwa [polyToLaurent1_coeff_nat, polyToLaurent1_coeff_nat] at hm
  -- Formal quotient `qZ := formalQuotZ A_poly S_poly` and its parity.
  let qZ : ℕ → ℤ := formalQuotZ A_poly S_poly
  have hqZ_parity : ∀ n : ℕ,
      qZ n = 2 * formalQuotZ A_poly T_poly n - (if n = N then 1 else 0) - (if n = N + 2 * k then 1 else 0) := by
    have hseq : (fun n => (qZ n : ℂ)) =
        fun n => ((2 * formalQuotZ A_poly T_poly n - (if n = N then 1 else 0) -
          (if n = N + 2 * k then 1 else 0) : ℤ) : ℂ) := by
      apply cprod_left_cancel (a := polySeq (A_poly.map (Int.castRingHom ℂ)))
        (by simp [polySeq, hA_poly_c0])
      rw [formalQuotZ_cprod hA_poly_c0]
      have hrhs : cprod (polySeq (A_poly.map (Int.castRingHom ℂ)))
          (fun n => ((2 * formalQuotZ A_poly T_poly n - (if n = N then 1 else 0) -
            (if n = N + 2 * k then 1 else 0) : ℤ) : ℂ)) =
          polySeq ((Polynomial.C 2 * T_poly - A_poly * (Polynomial.X ^ N + Polynomial.X ^ (N + 2 * k))).map
            (Int.castRingHom ℂ)) := by
        have hdecomp : (fun n => ((2 * formalQuotZ A_poly T_poly n - (if n = N then 1 else 0) -
              (if n = N + 2 * k then 1 else 0) : ℤ) : ℂ)) =
            fun n => (2 : ℂ) * (formalQuotZ A_poly T_poly n : ℂ) -
              polySeq ((Polynomial.X ^ N + Polynomial.X ^ (N + 2 * k) : ℤ[X]).map (Int.castRingHom ℂ)) n := by
          ext n
          simp only [polySeq, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
          push_cast; ring
        rw [hdecomp, cprod_sub_right, cprod_comm (polySeq _), cprod_const_mul, cprod_comm _ (polySeq _),
          formalQuotZ_cprod hA_poly_c0, cprod_polySeq_mul]
        ext n
        simp only [polySeq, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.coeff_sub, eq_intCast, Int.cast_ofNat]
        rw [show Polynomial.map (Int.castRingHom ℂ) (2 : ℤ[X]) = Polynomial.C (2 : ℂ) by
            rw [Polynomial.map_ofNat]; exact (Polynomial.C_ofNat (R := ℂ) 2).symm,
          Polynomial.coeff_C_mul]
      rw [hrhs, ← hS_poly_eq]
    intro n
    have hn := congrFun hseq n
    exact_mod_cast hn
  have heven : ∀ n, n ≠ N → n ≠ N + 2 * k → Even (qZ n) := fun n h1 h2 => by
    rw [hqZ_parity n, ite_eq_right h1, ite_eq_right h2, sub_zero, sub_zero]
    exact ⟨formalQuotZ A_poly T_poly n, by ring⟩
  have hodd1 : Odd (qZ N) := by
    rw [hqZ_parity N, ite_eq_left rfl, ite_eq_right (by omega : N ≠ N + 2 * k), sub_zero]
    exact ⟨formalQuotZ A_poly T_poly N - 1, by ring⟩
  have hodd2 : Odd (qZ (N + 2 * k)) := by
    rw [hqZ_parity (N + 2 * k), ite_eq_right (by omega : N + 2 * k ≠ N), ite_eq_left rfl, sub_zero]
    exact ⟨formalQuotZ A_poly T_poly (N + 2 * k) - 1, by ring⟩
  -- Run the energy helper + 3-step coefficient elimination!
  have hS_shift_for_energy : polyToLaurent1 S_poly = AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 *
      ((2 : ℤ) • (AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA * R_2j) -
        polyToLaurent1 A_poly * (1 + AddMonoidAlgebra.single (idx1 (k : ℤ)) ε_X) ^ 2) := by
    rw [hS_laur_shift, hS_laur_eq]
  obtain ⟨β, hβ0, hβ_sq_summ, hβ_norm, hR_bound⟩ :=
    discrete_test_1d_energy hj hk_pos hF0 hF_nn hG_nn hnorm_eq hlog_strict hA0 heq_lt
      hk_eq rfl hε_X hs₁ hs₂ hv_min_abs hD_eq hinter hA_poly_c0 hA_poly_laur hS_shift_for_energy
  obtain ⟨ε_out, η_out, hε_out, hη_out, hqZ_eq⟩ :=
    discrete_three_step_elim hk_pos hε_X hβ0 hβ_sq_summ hβ_norm heven hodd1 hodd2 hR_bound
  -- Recover `S_poly = A_poly * (C ε_out * X ^ N + C η_out * X ^ (N + 2 * k))` and lift back to `R_2j`.
  have hS_poly_final : S_poly =
      A_poly * (Polynomial.C ε_out * Polynomial.X ^ N + Polynomial.C η_out * Polynomial.X ^ (N + 2 * k)) := by
    have hq_poly : (fun n => (qZ n : ℂ)) =
        polySeq ((Polynomial.C ε_out * Polynomial.X ^ N +
          Polynomial.C η_out * Polynomial.X ^ (N + 2 * k) : ℤ[X]).map (Int.castRingHom ℂ)) := by
      ext n
      rw [hqZ_eq n]
      dsimp only [polySeq]
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X_pow]
      simp only [eq_intCast, Int.cast_add]
    have hcprod_eq := formalQuotZ_cprod (Q := S_poly) hA_poly_c0
    rw [show (fun n => (formalQuotZ A_poly S_poly n : ℂ)) = fun n => (qZ n : ℂ) from rfl,
      hq_poly, cprod_polySeq_mul] at hcprod_eq
    ext n
    have hn := congrFun hcprod_eq n
    simp only [polySeq, Polynomial.coeff_map, ← Polynomial.map_mul, eq_intCast] at hn
    exact_mod_cast hn.symm
  -- Convert `hS_poly_final` to `Laurent (Index 1)` and cancel the shift `single (idx1 N) 1` and `single (idx1 (-2 a₁ - v_min)) sA`.
  have hS_laur_final : S_laur =
      polyToLaurent1 A_poly * (AddMonoidAlgebra.single (idx1 0) ε_out +
        AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) η_out) := by
    have hmul_N : AddMonoidAlgebra.single (idx1 (N : ℤ)) (1 : ℤ) * S_laur =
        AddMonoidAlgebra.single (idx1 (N : ℤ)) (1 : ℤ) *
          (polyToLaurent1 A_poly * (AddMonoidAlgebra.single (idx1 0) ε_out +
            AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) η_out)) := by
      rw [← hS_laur_shift, hS_poly_final, polyToLaurent1_mul, mul_left_comm]
      congr 1
      ext u
      have hu_eq : u = idx1 (ofLex u 0) := by apply ofLex.injective; ext i; fin_cases i; rfl
      rw [hu_eq, mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, one_mul]
      have h0 : idx1 (N : ℤ) + idx1 0 = idx1 (N : ℤ) := by
        apply ofLex.injective; ext i; fin_cases i
        change ofLex (idx1 (N : ℤ)) 0 + ofLex (idx1 0) 0 = ofLex (idx1 (N : ℤ)) 0
        rw [ofLex_idx1, ofLex_idx1]; ring
      have h2k : idx1 (N : ℤ) + idx1 ((2 * k : ℕ) : ℤ) = idx1 ((N + 2 * k : ℕ) : ℤ) := by
        apply ofLex.injective; ext i; fin_cases i
        change ofLex (idx1 (N : ℤ)) 0 + ofLex (idx1 ((2 * k : ℕ) : ℤ)) 0 = ofLex (idx1 ((N + 2 * k : ℕ) : ℤ)) 0
        rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; omega
      rw [h0, h2k]
      set n := ofLex u 0
      change _ = (Finsupp.single (idx1 (N : ℤ)) ε_out +
        Finsupp.single (idx1 ((N + 2 * k : ℕ) : ℤ)) η_out) (idx1 n)
      rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hn : 0 ≤ n
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
        rw [hm, polyToLaurent1_coeff_nat, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X_pow]
        have h1 : (idx1 (m : ℤ) = idx1 (N : ℤ)) ↔ m = N := by
          constructor
          · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          · intro h; rw [h]
        have h2 : (idx1 (m : ℤ) = idx1 ((N + 2 * k : ℕ) : ℤ)) ↔ m = N + 2 * k := by
          constructor
          · intro h; have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
          · intro h; rw [h]
        simp only [h1, h2]
      · rw [polyToLaurent1_coeff_neg _ _ (by omega)]
        have hne1 : idx1 n ≠ idx1 (N : ℤ) := fun h => by
          have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
        have hne2 : idx1 n ≠ idx1 ((N + 2 * k : ℕ) : ℤ) := fun h => by
          have := congrFun (congrArg ofLex h) 0; rw [ofLex_idx1, ofLex_idx1] at this; omega
        rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
    have hinv : AddMonoidAlgebra.single (idx1 (-(N : ℤ))) (1 : ℤ) *
        AddMonoidAlgebra.single (idx1 (N : ℤ)) (1 : ℤ) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      have h0 : idx1 (-(N : ℤ)) + idx1 (N : ℤ) = 0 := by
        apply ofLex.injective; ext i; fin_cases i
        change ofLex (idx1 (-(N : ℤ))) 0 + ofLex (idx1 (N : ℤ)) 0 = 0
        rw [ofLex_idx1, ofLex_idx1]; ring
      rw [h0]; rfl
    calc S_laur = 1 * S_laur := (one_mul _).symm
      _ = AddMonoidAlgebra.single (idx1 (-(N : ℤ))) 1 * (AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 * S_laur) := by
          rw [← mul_assoc, hinv]
      _ = AddMonoidAlgebra.single (idx1 (-(N : ℤ))) 1 * (AddMonoidAlgebra.single (idx1 (N : ℤ)) 1 *
            (polyToLaurent1 A_poly * (AddMonoidAlgebra.single (idx1 0) ε_out +
              AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) η_out))) := by rw [hmul_N]
      _ = _ := by rw [← mul_assoc, hinv, one_mul]
  refine ⟨ε_out, η_out, hε_out, hη_out, ?_⟩
  have hcomb : (2 : ℤ) • (AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA * R_2j) =
      polyToLaurent1 A_poly * ((1 + X_laur) ^ 2 + AddMonoidAlgebra.single (idx1 0) ε_out +
        AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) η_out) := by
    have h1 := hS_laur_eq.symm.trans hS_laur_final
    have h2 : (2 : ℤ) • (AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA * R_2j) =
        polyToLaurent1 A_poly * (AddMonoidAlgebra.single (idx1 0) ε_out +
          AddMonoidAlgebra.single (idx1 ((2 * k : ℕ) : ℤ)) η_out) +
        polyToLaurent1 A_poly * (1 + X_laur) ^ 2 :=
      eq_add_of_sub_eq h1
    rw [h2]; ring
  have hinv_s : AddMonoidAlgebra.single (idx1 (2 * a₁ + v_min)) sA *
      AddMonoidAlgebra.single (idx1 (-2 * a₁ - v_min)) sA = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, hsA_sq]
    have h0 : idx1 (2 * a₁ + v_min) + idx1 (-2 * a₁ - v_min) = 0 := by
      apply ofLex.injective; ext i; fin_cases i
      change ofLex (idx1 (2 * a₁ + v_min)) 0 + ofLex (idx1 (-2 * a₁ - v_min)) 0 = 0
      rw [ofLex_idx1, ofLex_idx1]; ring
    rw [h0]; rfl
  have hmul_back := congrArg (fun L => AddMonoidAlgebra.single (idx1 (2 * a₁ + v_min)) sA * L) hcomb
  rw [mul_smul_comm, ← mul_assoc, hinv_s, one_mul, hA_poly_laur, ← mul_assoc,
    ← mul_assoc (AddMonoidAlgebra.single (idx1 (2 * a₁ + v_min)) sA),
    AddMonoidAlgebra.single_mul_single, hsA_sq] at hmul_back
  have hidx_2a1 : idx1 (2 * a₁ + v_min) + idx1 (-v_min) = idx1 (2 * a₁) := by
    apply ofLex.injective; ext i; fin_cases i
    change ofLex (idx1 (2 * a₁ + v_min)) 0 + ofLex (idx1 (-v_min)) 0 = ofLex (idx1 (2 * a₁)) 0
    rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; ring
  rw [hidx_2a1, mul_comm (AddMonoidAlgebra.single (idx1 (2 * a₁)) 1) A, mul_assoc, mul_comm A] at hmul_back
  rw [hmul_back]
  congr 1
  have hd_fac : d_laur = AddMonoidAlgebra.single (idx1 a₁) s₁ * (1 + X_laur) := by
    dsimp only [d_laur, X_laur]
    rw [mul_add, mul_one, AddMonoidAlgebra.single_mul_single]
    have hidx : idx1 a₁ + idx1 (k : ℤ) = idx1 a₂ := by
      apply ofLex.injective; ext i; fin_cases i
      change ofLex (idx1 a₁) 0 + ofLex (idx1 (k : ℤ)) 0 = ofLex (idx1 a₂) 0
      rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; omega
    have hc : s₁ * ε_X = s₂ := by dsimp only [ε_X]; rw [← mul_assoc, hs1_sq, one_mul]
    rw [hidx, hc]
  have hd_sq : d_laur ^ 2 = AddMonoidAlgebra.single (idx1 (2 * a₁)) 1 * (1 + X_laur) ^ 2 := by
    rw [hd_fac, mul_pow, sq (AddMonoidAlgebra.single (idx1 a₁) s₁), AddMonoidAlgebra.single_mul_single, hs1_sq]
    have hidx : idx1 a₁ + idx1 a₁ = idx1 (2 * a₁) := by
      apply ofLex.injective; ext i; fin_cases i
      change ofLex (idx1 a₁) 0 + ofLex (idx1 a₁) 0 = ofLex (idx1 (2 * a₁)) 0
      rw [ofLex_idx1, ofLex_idx1]; ring
    rw [hidx]
  rw [mul_add, mul_add, ← hd_sq, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    one_mul, one_mul]
  have h0 : idx1 (2 * a₁) + idx1 0 = idx1 (2 * a₁) := by
    apply ofLex.injective; ext i; fin_cases i
    change ofLex (idx1 (2 * a₁)) 0 + ofLex (idx1 0) 0 = ofLex (idx1 (2 * a₁)) 0
    rw [ofLex_idx1, ofLex_idx1]; ring
  have h2a2 : idx1 (2 * a₁) + idx1 ((2 * k : ℕ) : ℤ) = idx1 (2 * a₂) := by
    apply ofLex.injective; ext i; fin_cases i
    change ofLex (idx1 (2 * a₁)) 0 + ofLex (idx1 ((2 * k : ℕ) : ℤ)) 0 = ofLex (idx1 (2 * a₂)) 0
    rw [ofLex_idx1, ofLex_idx1, ofLex_idx1]; omega
  rw [h0, h2a2]

/-! ### 3. Multivariate Lift via Kronecker Specialization Keeping `t` Independent -/

private def discColexLt {s : ℕ} (u v : Index s) : Prop :=
  ∃ i : Fin s, ofLex u i < ofLex v i ∧ ∀ j : Fin s, i < j → ofLex u j = ofLex v j

private lemma discColexLt_trans {s : ℕ} {u v w : Index s}
    (h1 : discColexLt u v) (h2 : discColexLt v w) : discColexLt u w := by
  obtain ⟨i₁, hi₁, hhi₁⟩ := h1
  obtain ⟨i₂, hi₂, hhi₂⟩ := h2
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₂, by rw [hhi₁ i₂ hlt]; exact hi₂, fun j hj => by rw [hhi₁ j (lt_trans hlt hj), hhi₂ j hj]⟩
  · refine ⟨i₁, lt_trans hi₁ hi₂, fun j hj => by rw [hhi₁ j hj, hhi₂ j hj]⟩
  · refine ⟨i₁, by rw [← hhi₂ i₁ hgt]; exact hi₁, fun j hj => by rw [hhi₁ j hj, hhi₂ j (lt_trans hgt hj)]⟩

private lemma discColexLt_trichotomy {s : ℕ} (u v : Index s) :
    discColexLt u v ∨ u = v ∨ discColexLt v u := by
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hne : (Finset.univ.filter fun i : Fin s => ofLex u i ≠ ofLex v i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply huv; apply ofLex.injective; ext i
      by_contra h
      have : i ∈ Finset.univ.filter (fun i : Fin s => ofLex u i ≠ ofLex v i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    let S := Finset.univ.filter fun i : Fin s => ofLex u i ≠ ofLex v i
    let i₀ := S.max' hne
    have hi₀_ne : ofLex u i₀ ≠ ofLex v i₀ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hhi : ∀ j : Fin s, i₀ < j → ofLex u j = ofLex v j := fun j hj => by
      by_contra h
      exact absurd (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (not_le_of_gt hj)
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hlt, hhi⟩
    · exact Or.inr (Or.inr ⟨i₀, hgt, fun j hj => (hhi j hj).symm⟩)

private lemma disc_kronecker_lt_of_colexLt {s : ℕ} {u v : Index s} (h : discColexLt u v) :
    ∀ᶠ n in atTop, kroneckerHom s n u < kroneckerHom s n v := by
  obtain ⟨i₀, hi₀, hhi⟩ := h
  let B : ℕ := 1 + ∑ j : Fin s, (ofLex u j - ofLex v j).natAbs
  filter_upwards [eventually_ge_atTop (B + 1)] with n hn
  have hdiff : kroneckerHom s n v - kroneckerHom s n u =
      ∑ j : Fin s, (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ) := by
    simp only [kroneckerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Finset.sum_sub_distrib, sub_mul]
  have hsub_gt : 0 < kroneckerHom s n v - kroneckerHom s n u := by
    rw [hdiff]
    have hsplit : ∑ j : Fin s, (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ) =
        (ofLex v i₀ - ofLex u i₀) * (n : ℤ) ^ (i₀ : ℕ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
            (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), add_comm]
      congr 1; symm
      refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩) ?_
      intro j hj hnot
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hjgt : i₀ < j := lt_of_le_of_ne (le_of_not_gt fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)) hjne.symm
      rw [hhi j hjgt, sub_self, zero_mul]
    rw [hsplit]
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hmain : (n : ℤ) ^ (i₀ : ℕ) ≤ (ofLex v i₀ - ofLex u i₀) * (n : ℤ) ^ (i₀ : ℕ) := by
      have h1 : (1 : ℤ) ≤ ofLex v i₀ - ofLex u i₀ := by omega
      nlinarith [pow_nonneg hn_pos.le (i₀ : ℕ)]
    have htail_abs : |∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
        (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)| < (n : ℤ) ^ (i₀ : ℕ) := by
      cases hi0_val : (i₀ : ℕ) with
      | zero =>
        have hempty : Finset.univ.filter (fun j : Fin s => j < i₀) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
          exact Nat.zero_le _ |> fun h => by rw [← hi0_val] at h; exact h
        rw [hempty, Finset.sum_empty, abs_zero, pow_zero]; omega
      | succ m =>
        have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
            (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)| ≤
            ((∑ j : Fin s, (ofLex u j - ofLex v j).natAbs : ℕ) : ℤ) * (n : ℤ) ^ m := by
          calc |∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
                  (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)|
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
                  |(ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
                  ((ofLex u j - ofLex v j).natAbs : ℤ) * (n : ℤ) ^ m := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : (j : ℕ) ≤ m := by have : (j : ℕ) < (i₀ : ℕ) := (Finset.mem_filter.mp hj).2; omega
                rw [abs_mul, abs_of_nonneg (pow_nonneg hn_pos.le _)]
                have habs : |ofLex v j - ofLex u j| = ((ofLex u j - ofLex v j).natAbs : ℤ) := by
                  rw [← abs_neg, neg_sub, Int.natCast_natAbs]
                rw [habs]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) hjm) (Nat.cast_nonneg _)
            _ ≤ ∑ j : Fin s, ((ofLex u j - ofLex v j).natAbs : ℤ) * (n : ℤ) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ = ((∑ j : Fin s, (ofLex u j - ofLex v j).natAbs : ℕ) : ℤ) * (n : ℤ) ^ m := by
                rw [← Finset.sum_mul, Nat.cast_sum]
        have hlt_n : ((∑ j : Fin s, (ofLex u j - ofLex v j).natAbs : ℕ) : ℤ) < (n : ℤ) := by
          dsimp only [B] at hn; omega
        rw [pow_succ']
        exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_right hlt_n (pow_pos hn_pos m))
    linarith [(abs_lt.mp htail_abs).1]
  omega

private lemma disc_kronecker_avoids (s : ℕ) (v : Index s) (hv : v ≠ 0) :
    ∀ᶠ n in atTop, kroneckerHom s n v ≠ 0 := by
  rcases discColexLt_trichotomy 0 v with h1 | h2 | h3
  · filter_upwards [disc_kronecker_lt_of_colexLt h1] with n hn
    rw [map_zero] at hn; exact hn.ne'
  · exact absurd h2.symm hv
  · filter_upwards [disc_kronecker_lt_of_colexLt h3] with n hn
    rw [map_zero] at hn; exact hn.ne

private lemma disc_exists_colex_min {s : ℕ} {S : Finset (Index s)} (hS : S.Nonempty) :
    ∃ vmin ∈ S, ∀ v ∈ S, v ≠ vmin → discColexLt vmin v := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hSne : S.Nonempty
    · obtain ⟨vmin, hvmin_mem, hvmin⟩ := ih hSne
      rcases discColexLt_trichotomy a vmin with hlt | rfl | hgt
      · refine ⟨a, Finset.mem_insert_self a S, fun v hv hva => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact absurd rfl hva
        · by_cases hv_eq : v = vmin
          · exact hv_eq ▸ hlt
          · exact discColexLt_trans hlt (hvmin v hvS hv_eq)
      · exact absurd hvmin_mem ha
      · refine ⟨vmin, Finset.mem_insert_of_mem hvmin_mem, fun v hv hvv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact hgt
        · exact hvmin v hvS hvv
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
      exact ⟨a, Finset.mem_singleton_self a, fun v hv hva => absurd (Finset.mem_singleton.mp hv) hva⟩

/-- Lift a homomorphism `ψ : Index m →+ ℤ` to `Index (m + 1) →+ Index 2` keeping the first
coordinate `t` independent and applying `ψ` to the remaining `m` coordinates. -/
private def liftKroneckerHom {m : ℕ} (ψ : Index m →+ ℤ) : Index (m + 1) →+ Index 2 where
  toFun v := consIdx (headIdx v) (idx1Hom (ψ (tailIdx v)))
  map_zero' := by
    apply ofLex.injective; ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      fin_cases j
      change ofLex (idx1Hom (ψ (tailIdx 0))) 0 = 0
      have ht0 : tailIdx (0 : Index (m + 1)) = 0 := by apply ofLex.injective; ext k; rfl
      rw [ht0, map_zero, map_zero]; rfl
  map_add' u v := by
    rw [headIdx_add, tailIdx_add, map_add, map_add, consIdx_add]

/-- Dual torus map `Torus 2 → Torus (m + 1)` corresponding to `liftKroneckerHom ψ`. -/
private def liftDualMap {m : ℕ} (ψ : Index m →+ ℤ) (x : Torus 2) : Torus (m + 1) :=
  Fin.cons (x 0) (dualMap ψ (x 1))

private lemma liftDualMap_continuous {m : ℕ} (ψ : Index m →+ ℤ) :
    Continuous (liftDualMap ψ) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa [liftDualMap] using continuous_apply (0 : Fin 2)
  | succ j =>
    have h1 : Continuous (fun x : Torus 2 => dualMap ψ (x 1) j) :=
      (continuous_apply j).comp ((dualMap_cont ψ).comp (continuous_apply (1 : Fin 2)))
    simpa [liftDualMap] using h1

private lemma charF_liftKronecker {m : ℕ} (ψ : Index m →+ ℤ)
    (v : Index (m + 1)) (x : Torus 2) :
    charF (liftKroneckerHom ψ v) x = charF v (liftDualMap ψ x) := by
  have hx0 : x = Fin.cons (x 0) (Fin.tail x) := by
    ext i; cases i using Fin.cases <;> rfl
  change charF (consIdx (headIdx v) (idx1 (ψ (tailIdx v)))) x =
    charF v (Fin.cons (x 0) (dualMap ψ (x 1)))
  conv_lhs => rw [hx0]
  conv_rhs => rw [← consIdx_head_tail v]
  rw [charF_cons, charF_cons, tailIdx_consIdx, tailIdx_consIdx]
  congr 1
  have htail : Fin.tail x 0 = x 1 := rfl
  have hidx : charF (idx1 (ψ (tailIdx v))) (Fin.tail x) =
      (AddCircle.toCircle (ψ (tailIdx v) • x 1) : ℂ) := by
    change ∏ j : Fin 1, (AddCircle.toCircle (ofLex (idx1 (ψ (tailIdx v))) j • Fin.tail x j) : ℂ) = _
    rw [Fin.prod_univ_one, htail]; rfl
  rw [hidx]
  have hdual := charF_dualMap ψ (tailIdx v) (x 1)
  simpa [AddCircle.fourier_apply] using hdual.symm

private lemma torusEval_mapDomain_liftKronecker {m : ℕ} (ψ : Index m →+ ℤ)
    (F : Laurent (Index (m + 1))) (x : Torus 2) :
    torusEval (AddMonoidAlgebra.mapDomain (liftKroneckerHom ψ) F) x =
      torusEval F (liftDualMap ψ x) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero =>
    change torusEval (0 : Laurent (Index 2)) x = torusEval (0 : Laurent (Index (m + 1))) (liftDualMap ψ x)
    rw [← evalHom_apply, ← evalHom_apply, map_zero, map_zero]
  | add p q hp hq =>
    change torusEval (AddMonoidAlgebra.mapDomainRingHom ℤ (liftKroneckerHom ψ) (p + q)) x = _
    rw [map_add, ← evalHom_apply, map_add, evalHom_apply, evalHom_apply]
    change torusEval (AddMonoidAlgebra.mapDomain (liftKroneckerHom ψ) p) x +
      torusEval (AddMonoidAlgebra.mapDomain (liftKroneckerHom ψ) q) x = _
    rw [hp, hq]
    symm
    rw [← evalHom_apply, map_add, evalHom_apply, evalHom_apply]
  | single v c =>
    rw [AddMonoidAlgebra.mapDomain_single, torusEval_single, torusEval_single,
      charF_liftKronecker]

/-- Equidistribution along `liftDualMap (kroneckerHom m n)` for any continuous `g : Torus (m + 1) → ℝ`. -/
private lemma tendsto_integral_liftKronecker {m : ℕ} (g : C(Torus (m + 1), ℝ)) :
    Tendsto (fun n : ℕ => ∫ x : Torus 2, g (liftDualMap (kroneckerHom m n) x))
      atTop (𝓝 (∫ z : Torus (m + 1), g z)) := by
  have hcons_cont : Continuous (fun p : UnitAddCircle × Torus m =>
      Fin.cons (α := fun _ : Fin (m + 1) => UnitAddCircle) p.1 p.2) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => simpa using continuous_fst
    | succ j =>
      simpa using (show Continuous (fun p : UnitAddCircle × Torus m => p.2 j) from
        (continuous_apply j).comp continuous_snd)
  have hg_prod_cont : Continuous (fun p : UnitAddCircle × Torus m => g (Fin.cons p.1 p.2)) :=
    g.continuous.comp hcons_cont
  let G : Torus m → ℝ := fun y => ∫ t : UnitAddCircle, g (Fin.cons t y)
  have hG_cont : Continuous G := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_prod_cont.continuousOn
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : UnitAddCircle => C) ?_ ?_
      (integrable_const C) ?_
    · intro y; exact (hg_prod_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro y; exact Filter.Eventually.of_forall fun t => hC (t, y) (Set.mem_univ _)
    · exact Filter.Eventually.of_forall fun t =>
        hg_prod_cont.comp (continuous_const.prodMk continuous_id)
  -- Fubini on `Torus 2` turns `∫ x : Torus 2, g (liftDualMap ψ x)` into `∫ s : UnitAddCircle, G (dualMap ψ s)`.
  let e2 : Torus 2 ≃ᵐ UnitAddCircle × Torus 1 :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0
  have hmp2 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0).symm
  let e1 : Torus 1 ≃ᵐ UnitAddCircle := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hstep_n : ∀ n : ℕ,
      (∫ x : Torus 2, g (liftDualMap (kroneckerHom m n) x)) =
        ∫ s : UnitAddCircle, G (dualMap (kroneckerHom m n) s) := fun n => by
    have hcont2 : Continuous (fun p : UnitAddCircle × Torus 1 =>
        g (liftDualMap (kroneckerHom m n) (e2.symm p))) := by
      have he2_cont : Continuous e2.symm := continuous_pi fun i => by
        cases i using Fin.cases with
        | zero => simpa [e2, MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_fst
        | succ j =>
          simpa [e2, MeasurableEquiv.piFinSuccAbove_symm_apply] using
            (show Continuous (fun p : UnitAddCircle × Torus 1 => p.2 j) from
              (continuous_apply j).comp continuous_snd)
      exact (g.continuous.comp (liftDualMap_continuous _)).comp he2_cont
    have hint2 : Integrable (fun p : UnitAddCircle × Torus 1 =>
        g (liftDualMap (kroneckerHom m n) (e2.symm p))) (volume.prod volume) :=
      hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrew : ∀ (t : UnitAddCircle) (y1 : Torus 1),
        liftDualMap (kroneckerHom m n) (e2.symm (t, y1)) =
          Fin.cons t (dualMap (kroneckerHom m n) (e1 y1)) := fun t y1 => by
      have h0 : (e2.symm (t, y1)) 0 = t := by simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have h1 : (e2.symm (t, y1)) 1 = y1 0 := by simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
      dsimp only [liftDualMap, e1, MeasurableEquiv.funUnique]
      rw [h0, h1]; rfl
    calc (∫ x : Torus 2, g (liftDualMap (kroneckerHom m n) x))
        = ∫ p : UnitAddCircle × Torus 1,
            g (liftDualMap (kroneckerHom m n) (e2.symm p)) ∂(volume.prod volume) :=
          (hmp2.integral_comp' (g := fun x => g (liftDualMap (kroneckerHom m n) x))).symm
      _ = ∫ y1 : Torus 1, ∫ t : UnitAddCircle, g (liftDualMap (kroneckerHom m n) (e2.symm (t, y1))) :=
          MeasureTheory.integral_prod_symm _ hint2
      _ = ∫ y1 : Torus 1, G (dualMap (kroneckerHom m n) (e1 y1)) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y1 => ?_)
          dsimp only [G]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only; rw [hrew t y1]
      _ = ∫ s : UnitAddCircle, G (dualMap (kroneckerHom m n) s) :=
          hmp1.integral_comp' (g := fun s => G (dualMap (kroneckerHom m n) s))
  -- Fubini on `Torus (m + 1)`: `∫ y : Torus m, G y = ∫ z : Torus (m + 1), g z`.
  have htarget : (∫ y : Torus m, G y) = ∫ z : Torus (m + 1), g z := by
    let em : Torus (m + 1) ≃ᵐ UnitAddCircle × Torus m :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0
    have hmpm := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0).symm
    have hem : ∀ p : UnitAddCircle × Torus m, em.symm p = Fin.cons p.1 p.2 := fun p => by
      ext i; simp [em, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hintm : Integrable (fun p : UnitAddCircle × Torus m => g (Fin.cons p.1 p.2)) (volume.prod volume) :=
      hg_prod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc (∫ y : Torus m, G y)
        = ∫ p : UnitAddCircle × Torus m, g (Fin.cons p.1 p.2) ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod_symm _ hintm).symm
      _ = ∫ p : UnitAddCircle × Torus m, g (em.symm p) ∂(volume.prod volume) := by simp_rw [hem]
      _ = ∫ z : Torus (m + 1), g z := hmpm.integral_comp' (g := fun z => g z)
  simp_rw [hstep_n]
  rw [← htarget]
  let GC : Manuscript.D23.Trig m := ⟨fun y => Complex.ofReal (G y), Complex.continuous_ofReal.comp hG_cont⟩
  have hlimC := Manuscript.D26.weyl_equidist (s := m) (ψ := kroneckerHom m)
    (fun v hv => disc_kronecker_avoids m v hv) GC
  have hre := (Complex.continuous_re.tendsto _).comp hlimC
  have hlhs : ∀ n : ℕ, (∫ s : UnitAddCircle, GC (dualMap (kroneckerHom m n) s)).re =
      ∫ s : UnitAddCircle, G (dualMap (kroneckerHom m n) s) := fun n => by
    rw [show (fun s : UnitAddCircle => GC (dualMap (kroneckerHom m n) s)) =
        fun s => RCLike.ofReal (K := ℂ) (G (dualMap (kroneckerHom m n) s)) from rfl,
      integral_ofReal]; rfl
  have hrhs : (∫ y : Torus m, GC y).re = ∫ y : Torus m, G y := by
    rw [show (fun y : Torus m => GC y) = fun y => RCLike.ofReal (K := ℂ) (G y) from rfl,
      integral_ofReal]; rfl
  simpa only [Function.comp_def, hlhs, hrhs] using hre

/-- Layer specialization under `liftKroneckerHom ψ`:
`layer (mapDomain (liftKroneckerHom ψ) F) r = mapDomain (idx1Hom ∘ ψ) (layer F r)`. -/
private lemma layer_mapDomain_liftKronecker {m : ℕ} (ψ : Index m →+ ℤ)
    (F : Laurent (Index (m + 1))) (r : ℕ) :
    layer (AddMonoidAlgebra.mapDomain (liftKroneckerHom ψ) F) r =
      AddMonoidAlgebra.mapDomain (idx1Hom.comp ψ) (layer F r) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp [layer]
  | add p q hp hq =>
    have hlayer_add : ∀ {s : ℕ} (P Q : Laurent (Index (s + 1))),
        layer (P + Q) r = layer P r + layer Q r := fun P Q => by
      ext u; change (layer (P + Q) r).coeff u = (layer P r).coeff u + (layer Q r).coeff u
      rw [layer_coeff, layer_coeff, layer_coeff]; rfl
    change layer (AddMonoidAlgebra.mapDomainRingHom ℤ (liftKroneckerHom ψ) (p + q)) r =
      AddMonoidAlgebra.mapDomainRingHom ℤ (idx1Hom.comp ψ) (layer (p + q) r)
    rw [map_add, hlayer_add, hlayer_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | single v c =>
    rw [AddMonoidAlgebra.mapDomain_single]
    have hlayer_single : ∀ {s : ℕ} (w : Index (s + 1)) (a : ℤ),
        layer (AddMonoidAlgebra.single w a) r =
          if headIdx w = (r : ℤ) then AddMonoidAlgebra.single (tailIdx w) a else 0 := fun w a => by
      ext u
      rw [layer_coeff]
      change (Finsupp.single w a) (consIdx (r : ℤ) u) = _
      rw [Finsupp.single_apply]
      by_cases hr : headIdx w = (r : ℤ)
      · rw [ite_eq_left hr]
        change _ = (Finsupp.single (tailIdx w) a) u
        rw [Finsupp.single_apply]
        have hiff : consIdx (r : ℤ) u = w ↔ u = tailIdx w := by
          constructor
          · intro h; rw [← h, tailIdx_consIdx]
          · intro h; rw [← consIdx_head_tail w, hr, h]
        by_cases ht : u = tailIdx w
        · rw [ite_eq_left (hiff.mpr ht), ite_eq_left ht]
        · rw [ite_eq_right (fun h => ht (hiff.mp h)), ite_eq_right ht]
      · rw [ite_eq_right hr]
        have hne : consIdx (r : ℤ) u ≠ w := fun h => hr (by rw [← h, headIdx_consIdx])
        rw [ite_eq_right hne]; rfl
    rw [hlayer_single, hlayer_single]
    have hhd : headIdx (liftKroneckerHom ψ v) = headIdx v := headIdx_consIdx _ _
    have htl : tailIdx (liftKroneckerHom ψ v) = idx1 (ψ (tailIdx v)) := tailIdx_consIdx _ _
    rw [hhd, htl]
    split_ifs
    · rw [AddMonoidAlgebra.mapDomain_single]; rfl
    · simp

/-- Multivariate discrete coefficient test (`first_limit_second.tex` line 91):
lifts `discrete_test_1d` to arbitrary `m` variables via Kronecker specialization. -/
theorem discrete_test_multivar {m j : ℕ} (hj : 1 ≤ j)
    {F G : Laurent (Index (m + 1))}
    (hF0 : F ≠ 0)
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖)
    (hlog : logMeasure F ≤ Real.log rho)
    (hA0 : layer F 0 ≠ 0)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    {v₁ v₂ : Index m} {s₁ s₂ : ℤ}
    (hv12 : v₁ ≠ v₂) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1)
    (hD_eq : layer F j - layer G j =
      (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer F 0)
    (hinter : ∀ k, 1 ≤ k → k < j →
      layer F (j + k) - layer G (j + k) -
        (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer G k = 0)
    (hA_lt_log2 : logMeasure (layer F 0) < Real.log 2) :
    ∃ ε η : ℤ, |ε| = 1 ∧ |η| = 1 ∧
      (2 : ℤ) • (layer F (2 * j) - layer G (2 * j) -
        (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer G j) =
      ((AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) ^ 2 +
        AddMonoidAlgebra.single (v₁ + v₁) ε + AddMonoidAlgebra.single (v₂ + v₂) η) * layer F 0 := by
  -- WLOG assume `discColexLt v₁ v₂` (otherwise swap `(v₁, s₁)` and `(v₂, s₂)`).
  suffices hord : ∀ (u₁ u₂ : Index m) (t₁ t₂ : ℤ),
      discColexLt u₁ u₂ → |t₁| = 1 → |t₂| = 1 →
      layer F j - layer G j =
        (AddMonoidAlgebra.single u₁ t₁ + AddMonoidAlgebra.single u₂ t₂) * layer F 0 →
      (∀ k, 1 ≤ k → k < j →
        layer F (j + k) - layer G (j + k) -
          (AddMonoidAlgebra.single u₁ t₁ + AddMonoidAlgebra.single u₂ t₂) * layer G k = 0) →
      ∃ ε η : ℤ, |ε| = 1 ∧ |η| = 1 ∧
        (2 : ℤ) • (layer F (2 * j) - layer G (2 * j) -
          (AddMonoidAlgebra.single u₁ t₁ + AddMonoidAlgebra.single u₂ t₂) * layer G j) =
        ((AddMonoidAlgebra.single u₁ t₁ + AddMonoidAlgebra.single u₂ t₂) ^ 2 +
          AddMonoidAlgebra.single (u₁ + u₁) ε + AddMonoidAlgebra.single (u₂ + u₂) η) * layer F 0 by
    rcases discColexLt_trichotomy v₁ v₂ with h12 | heq | h21
    · exact hord v₁ v₂ s₁ s₂ h12 hs₁ hs₂ hD_eq hinter
    · exact absurd heq hv12
    · have hD' : layer F j - layer G j =
          (AddMonoidAlgebra.single v₂ s₂ + AddMonoidAlgebra.single v₁ s₁) * layer F 0 := by
        rw [add_comm (AddMonoidAlgebra.single v₂ s₂)]; exact hD_eq
      have hi' : ∀ k, 1 ≤ k → k < j →
          layer F (j + k) - layer G (j + k) -
            (AddMonoidAlgebra.single v₂ s₂ + AddMonoidAlgebra.single v₁ s₁) * layer G k = 0 := fun k hk1 hkj => by
        rw [add_comm (AddMonoidAlgebra.single v₂ s₂)]; exact hinter k hk1 hkj
      obtain ⟨ε, η, hε, hη, heq⟩ := hord v₂ v₁ s₂ s₁ h21 hs₂ hs₁ hD' hi'
      refine ⟨η, ε, hη, hε, ?_⟩
      rw [add_comm (AddMonoidAlgebra.single v₁ s₁) (AddMonoidAlgebra.single v₂ s₂)]
      convert heq using 2
      abel
  intro u₁ u₂ t₁ t₂ hu12 ht₁ ht₂ hD_eq' hinter'
  set A := layer F 0
  set d_laur : Laurent (Index m) := AddMonoidAlgebra.single u₁ t₁ + AddMonoidAlgebra.single u₂ t₂
  set R_2j : Laurent (Index m) := layer F (2 * j) - layer G (2 * j) - d_laur * layer G j
  -- Pick `v_min` = colex minimum of `A.coeff.support`; its coefficient has `|A.coeff v_min| = 1`.
  have hAsupp : A.coeff.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    exact hA0 (by ext u; exact congrFun (congrArg DFunLike.coe hempty) u)
  obtain ⟨v_min, hv_min_mem, hv_min⟩ := disc_exists_colex_min hAsupp
  -- `|A.coeff v_min| = 1` via `vertex_coeff_pm_one` with a strictly separating weight `w` for `discColexLt`!
  have hv_min_abs : |A.coeff v_min| = 1 := by
    have hev_a : ∀ᶠ n : ℕ in atTop,
        ∀ u ∈ A.coeff.support, ∀ v ∈ A.coeff.support, discColexLt u v → kroneckerHom m n u < kroneckerHom m n v := by
      rw [Filter.eventually_all_finset]; intro u _
      rw [Filter.eventually_all_finset]; intro v _
      by_cases huv : discColexLt u v
      · exact (disc_kronecker_lt_of_colexLt huv).mono fun _ hn _ => hn
      · exact Filter.Eventually.of_forall fun _ h => absurd h huv
    obtain ⟨n_w, hn_w⟩ := hev_a.exists
    let w : Fin m → ℝ := fun i => (n_w : ℝ) ^ (i : ℕ)
    have hdot : ∀ u : Index m, dotW w u = ((kroneckerHom m n_w u : ℤ) : ℝ) := fun u => by
      dsimp only [dotW, w, kroneckerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      push_cast; refine Finset.sum_congr rfl fun i _ => by ring
    have hstrict : ∀ u ∈ A.coeff.support, u ≠ v_min → dotW w v_min < dotW w u := by
      intro u hu hne
      have hkl : kroneckerHom m n_w v_min < kroneckerHom m n_w u :=
        hn_w v_min hv_min_mem u hu (hv_min u hu hne)
      rw [hdot, hdot]; exact_mod_cast hkl
    rcases vertex_coeff_pm_one hA0 hA_lt_log2 hv_min_mem hstrict with h | h <;> simp [h]
  -- Build finite set `U_fin` containing all exponents of both sides of the target identity + `{u₁, u₂}`!
  let U_fin : Finset (Index m) :=
    A.coeff.support ∪ R_2j.coeff.support ∪
      ((d_laur ^ 2) * A).coeff.support ∪
      (A.coeff.support.image fun u => (u₁ + u₁) + u) ∪
      (A.coeff.support.image fun u => (u₂ + u₂) + u) ∪
      {u₁, u₂}
  -- Since logMeasure F ≤ log rho < 32309 / 100000, the regularized integral can be kept below 32312 / 100000.
  have hlog_lt : logMeasure F < (32312 : ℝ) / 100000 := by
    have := log_rho_lt; linarith
  obtain ⟨k₀, hk₀⟩ := ((tendsto_regLog_logMeasure hF0).eventually (gt_mem_nhds hlog_lt)).exists
  set δ : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let g_δ : C(Torus (m + 1), ℝ) :=
    ⟨fun z => (1 / 2 : ℝ) * Real.log (‖torusEval F z‖ ^ 2 + δ),
      continuous_const.mul (Continuous.log (((torusEval F).continuous.norm.pow 2).add continuous_const)
        fun z => (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ_pos).ne')⟩
  have hlim_g := tendsto_integral_liftKronecker g_δ
  have hg_δ_lt : (∫ z : Torus (m + 1), g_δ z) < (32315 : ℝ) / 100000 := by
    change (∫ z : Torus (m + 1), (1 / 2 : ℝ) * Real.log (‖torusEval F z‖ ^ 2 + δ)) < (32315 : ℝ) / 100000
    linarith only [hk₀]
  have hev_log : ∀ᶠ n : ℕ in atTop,
      (∫ x : Torus 2, g_δ (liftDualMap (kroneckerHom m n) x)) < (32315 : ℝ) / 100000 :=
    hlim_g.eventually (gt_mem_nhds hg_δ_lt)
  have hev_ord : ∀ᶠ n : ℕ in atTop,
      ∀ u ∈ U_fin, ∀ v ∈ U_fin, discColexLt u v → kroneckerHom m n u < kroneckerHom m n v := by
    rw [Filter.eventually_all_finset]
    intro u _
    rw [Filter.eventually_all_finset]
    intro v _
    by_cases h : discColexLt u v
    · exact (disc_kronecker_lt_of_colexLt h).mono fun _ hn _ => hn
    · exact Filter.Eventually.of_forall fun _ hc => absurd hc h
  obtain ⟨n, hn_log, hn_ord⟩ := (hev_log.and hev_ord).exists
  set ψ := kroneckerHom m n
  have hψ_inj : Set.InjOn ψ (U_fin : Set (Index m)) := by
    intro u hu v hv heq
    rcases discColexLt_trichotomy u v with h1 | h2 | h3
    · exact absurd heq (hn_ord u hu v hv h1).ne
    · exact h2
    · exact absurd heq.symm (hn_ord v hv u hu h3).ne
  -- Specialize `F, G` to `F₁, G₁ : Laurent (Index 2)` via `liftKroneckerHom ψ`.
  set Φ := liftKroneckerHom ψ
  set ψ1 : Index m →+ Index 1 := idx1Hom.comp ψ
  set F₁ : Laurent (Index 2) := AddMonoidAlgebra.mapDomain Φ F
  set G₁ : Laurent (Index 2) := AddMonoidAlgebra.mapDomain Φ G
  have hF₁_nn : ∀ v ∈ F₁.coeff.support, 0 ≤ headIdx v := by
    intro v hv
    have hmem := Finsupp.mapDomain_support hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
    rw [show headIdx (Φ w) = headIdx w from headIdx_consIdx _ _]
    exact hF_nn w hw
  have hG₁_nn : ∀ v ∈ G₁.coeff.support, 0 ≤ headIdx v := by
    intro v hv
    have hmem := Finsupp.mapDomain_support hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
    rw [show headIdx (Φ w) = headIdx w from headIdx_consIdx _ _]
    exact hG_nn w hw
  have hnorm₁ : ∀ x : Torus 2, ‖torusEval F₁ x‖ = ‖torusEval G₁ x‖ := fun x => by
    rw [torusEval_mapDomain_liftKronecker, torusEval_mapDomain_liftKronecker, hnorm_eq]
  have hA_sub : A.coeff.support ⊆ U_fin := by
    intro u hu; simp only [U_fin, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hu))))
  have hcoeff_map : ∀ (R : Laurent (Index m)) (u : Index m),
      R.coeff.support ⊆ U_fin → u ∈ U_fin →
      (AddMonoidAlgebra.mapDomain ψ1 R).coeff (ψ1 u) = R.coeff u := by
    intro R u hR hu
    change Finsupp.mapDomain ψ1 R.coeff (ψ1 u) = R.coeff u
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single u]
    · exact Finsupp.single_eq_same
    · intro y hy hyu
      refine Finsupp.single_eq_of_ne fun heq => hyu (hψ_inj (hR hy) hu ?_)
      have h0 := congrFun (congrArg ofLex heq.symm) 0
      change ofLex (idx1 (ψ y)) 0 = ofLex (idx1 (ψ u)) 0 at h0
      rwa [ofLex_idx1, ofLex_idx1] at h0
    · intro hnot
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, zero_apply]
  have hA₁_eq : layer F₁ 0 = AddMonoidAlgebra.mapDomain ψ1 A := layer_mapDomain_liftKronecker ψ F 0
  have hA₁_min_abs : |(layer F₁ 0).coeff (idx1 (ψ v_min))| = 1 := by
    rw [hA₁_eq, show idx1 (ψ v_min) = ψ1 v_min from rfl, hcoeff_map A v_min hA_sub (hA_sub hv_min_mem)]
    exact hv_min_abs
  have hA₁_ne : layer F₁ 0 ≠ 0 := by
    intro h0; rw [h0] at hA₁_min_abs; simp at hA₁_min_abs
  have hF₁_ne : F₁ ≠ 0 := by
    intro h0; apply hA₁_ne; rw [h0]; simp [layer]
  have hA₁_min_le : ∀ w ∈ (layer F₁ 0).coeff.support, ψ v_min ≤ ofLex w 0 := by
    intro w hw
    rw [hA₁_eq] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    change ψ v_min ≤ ψ u
    by_cases heq : u = v_min
    · rw [heq]
    · exact (hn_ord v_min (hA_sub hv_min_mem) u (hA_sub hu) (hv_min u hu heq)).le
  have hlog₁ : logMeasure F₁ < (32315 : ℝ) / 100000 := by
    have hF₁_int := (log_integrable hF₁_ne).1
    have hF₁_ae := (log_integrable hF₁_ne).2
    have hle : logMeasure F₁ ≤ ∫ x : Torus 2, g_δ (liftDualMap ψ x) := by
      have hint_rhs : Integrable (fun x : Torus 2 => g_δ (liftDualMap ψ x)) volume :=
        (g_δ.continuous.comp (liftDualMap_continuous ψ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine MeasureTheory.integral_mono_ae hF₁_int hint_rhs ?_
      filter_upwards [hF₁_ae] with x hx
      have hpos : 0 < ‖torusEval F₁ x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
      change Real.log ‖torusEval F₁ x‖ ≤ (1 / 2 : ℝ) * Real.log (‖torusEval F (liftDualMap ψ x)‖ ^ 2 + δ)
      rw [← torusEval_mapDomain_liftKronecker ψ F x,
        show Real.log ‖torusEval F₁ x‖ = (1 / 2 : ℝ) * Real.log (‖torusEval F₁ x‖ ^ 2) by
          rw [Real.log_pow]; ring]
      have := Real.log_le_log (sq_pos_of_pos hpos) (le_add_of_nonneg_right hδ_pos.le)
      linarith
    exact hle.trans_lt hn_log
  have heq₁_lt : ∀ i < j, layer F₁ i = layer G₁ i := fun i hi => by
    rw [layer_mapDomain_liftKronecker, layer_mapDomain_liftKronecker, heq_lt i hi]
  have hD₁_eq : layer F₁ j - layer G₁ j =
      (AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂) * layer F₁ 0 := by
    rw [layer_mapDomain_liftKronecker, layer_mapDomain_liftKronecker, hA₁_eq]
    change AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (layer F j) -
      AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (layer G j) = _
    rw [← map_sub, hD_eq', map_mul, map_add]
    congr 1
    change AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₁ t₁) +
      AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₂ t₂) = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]; rfl
  have hinter₁ : ∀ k, 1 ≤ k → k < j →
      layer F₁ (j + k) - layer G₁ (j + k) -
        (AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂) * layer G₁ k = 0 := by
    intro k hk1 hkj
    rw [layer_mapDomain_liftKronecker, layer_mapDomain_liftKronecker, layer_mapDomain_liftKronecker]
    have hmap_d : AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 d_laur =
        AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂ := by
      dsimp only [d_laur]; rw [map_add]
      change AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₁ t₁) +
        AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₂ t₂) = _
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]; rfl
    rw [← hmap_d]
    change AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (layer F (j + k)) -
      AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (layer G (j + k)) -
      AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 d_laur * AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (layer G k) = 0
    rw [← map_mul, ← map_sub, ← map_sub, hinter' k hk1 hkj, map_zero]
  have hu1_mem : u₁ ∈ U_fin := by simp [U_fin]
  have hu2_mem : u₂ ∈ U_fin := by simp [U_fin]
  have hψu12 : ψ u₁ < ψ u₂ := hn_ord u₁ hu1_mem u₂ hu2_mem hu12
  -- Apply `discrete_test_1d` at this single large `n`!
  obtain ⟨ε, η, hε, hη, hid₁⟩ :=
    discrete_test_1d hj hF₁_ne hF₁_nn hG₁_nn hnorm₁ hlog₁ hA₁_ne heq₁_lt hA₁_min_le
      hA₁_min_abs hψu12 ht₁ ht₂ hD₁_eq hinter₁
  -- Lift `hid₁` back to `Laurent (Index m)` using `hψ_inj` on `U_fin`!
  let LHS : Laurent (Index m) := (2 : ℤ) • R_2j
  let RHS : Laurent (Index m) :=
    (d_laur ^ 2 + AddMonoidAlgebra.single (u₁ + u₁) ε + AddMonoidAlgebra.single (u₂ + u₂) η) * A
  have hmap_eq : AddMonoidAlgebra.mapDomain ψ1 LHS = AddMonoidAlgebra.mapDomain ψ1 RHS := by
    have hL : AddMonoidAlgebra.mapDomain ψ1 LHS =
        (2 : ℤ) • (layer F₁ (2 * j) - layer G₁ (2 * j) -
          (AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂) * layer G₁ j) := by
      dsimp only [LHS, R_2j]
      change AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 ((2 : ℤ) • _) = _
      rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, map_sub, map_sub, map_mul]
      rw [layer_mapDomain_liftKronecker, layer_mapDomain_liftKronecker, layer_mapDomain_liftKronecker]
      have hd : AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 d_laur =
          AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂ := by
        dsimp only [d_laur]; rw [map_add]
        change AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₁ t₁) +
          AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₂ t₂) = _
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]; rfl
      rw [hd]; rfl
    have hR : AddMonoidAlgebra.mapDomain ψ1 RHS =
        ((AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂) ^ 2 +
          AddMonoidAlgebra.single (idx1 (2 * ψ u₁)) ε + AddMonoidAlgebra.single (idx1 (2 * ψ u₂)) η) * layer F₁ 0 := by
      dsimp only [RHS]
      change AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 _ = _
      rw [map_mul, map_add, map_add, map_pow, hA₁_eq]
      congr 1
      have hd : AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 d_laur =
          AddMonoidAlgebra.single (idx1 (ψ u₁)) t₁ + AddMonoidAlgebra.single (idx1 (ψ u₂)) t₂ := by
        dsimp only [d_laur]; rw [map_add]
        change AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₁ t₁) +
          AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single u₂ t₂) = _
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]; rfl
      have h1 : AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (AddMonoidAlgebra.single (u₁ + u₁) ε) =
          AddMonoidAlgebra.single (idx1 (2 * ψ u₁)) ε := by
        change AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single (u₁ + u₁) ε) = _
        rw [AddMonoidAlgebra.mapDomain_single]
        congr 1
        change idx1 (ψ (u₁ + u₁)) = idx1 (2 * ψ u₁)
        rw [map_add, two_mul]
      have h2 : AddMonoidAlgebra.mapDomainRingHom ℤ ψ1 (AddMonoidAlgebra.single (u₂ + u₂) η) =
          AddMonoidAlgebra.single (idx1 (2 * ψ u₂)) η := by
        change AddMonoidAlgebra.mapDomain ψ1 (AddMonoidAlgebra.single (u₂ + u₂) η) = _
        rw [AddMonoidAlgebra.mapDomain_single]
        congr 1
        change idx1 (ψ (u₂ + u₂)) = idx1 (2 * ψ u₂)
        rw [map_add, two_mul]
      rw [hd, h1, h2]
    rw [hL, hR]; exact hid₁
  have hLHS_sub : LHS.coeff.support ⊆ U_fin := by
    intro u hu
    have hne : LHS.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
    have hne' : R_2j.coeff u ≠ 0 := fun h0 => hne (by
      change ((2 : ℤ) • R_2j.coeff) u = 0; rw [smul_apply, h0, smul_zero])
    have hmem : u ∈ R_2j.coeff.support := Finsupp.mem_support_iff.mpr hne'
    simp only [U_fin, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))
  have hRHS_sub : RHS.coeff.support ⊆ U_fin := by
    intro u hu
    have hrew : RHS = (d_laur ^ 2) * A +
        AddMonoidAlgebra.single (u₁ + u₁) ε * A + AddMonoidAlgebra.single (u₂ + u₂) η * A := by
      dsimp only [RHS]; ring
    rw [hrew] at hu
    have hsub1 := Finsupp.support_add hu
    rcases Finset.mem_union.mp hsub1 with h12 | h3
    · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
      · simp only [U_fin, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      · have hne : (AddMonoidAlgebra.single (u₁ + u₁) ε * A).coeff u ≠ 0 := Finsupp.mem_support_iff.mp h2
        rw [single_mul_coeff] at hne
        have hy : u - (u₁ + u₁) ∈ A.coeff.support := Finsupp.mem_support_iff.mpr fun h0 => by
          rw [h0, mul_zero] at hne; exact hne rfl
        have hueq : u = (u₁ + u₁) + (u - (u₁ + u₁)) := by abel
        rw [hueq]
        simp only [U_fin, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hy)))
    · have hne : (AddMonoidAlgebra.single (u₂ + u₂) η * A).coeff u ≠ 0 := Finsupp.mem_support_iff.mp h3
      rw [single_mul_coeff] at hne
      have hy : u - (u₂ + u₂) ∈ A.coeff.support := Finsupp.mem_support_iff.mpr fun h0 => by
        rw [h0, mul_zero] at hne; exact hne rfl
      have hueq : u = (u₂ + u₂) + (u - (u₂ + u₂)) := by abel
      rw [hueq]
      simp only [U_fin, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hy))
  refine ⟨ε, η, hε, hη, ?_⟩
  ext u
  by_cases hu : u ∈ U_fin
  · have h1 := congrArg (fun R : Laurent (Index 1) => R.coeff (ψ1 u)) hmap_eq
    rwa [hcoeff_map LHS u hLHS_sub hu, hcoeff_map RHS u hRHS_sub hu] at h1
  · have hL : LHS.coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hu (hLHS_sub h)
    have hR : RHS.coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hu (hRHS_sub h)
    rw [hL, hR]

/-! ### 4. Excluding Equal Signs (`first_limit_second.tex` Section 5.2) -/

/-- Pointwise inversion of `B^2 * exp(-3 u) ≤ M_p * u` into `B^2 / (M_p + 3 B^2) ≤ u`. -/
private lemma u_lower_of_soft {u B_norm M_p : ℝ} (hu : 0 ≤ u) (hM : 0 < M_p)
    (hsoft : B_norm ^ 2 * Real.exp (-3 * u) ≤ M_p * u) :
    B_norm ^ 2 / (M_p + 3 * B_norm ^ 2) ≤ u := by
  have hden : 0 < M_p + 3 * B_norm ^ 2 := by nlinarith [sq_nonneg B_norm]
  rw [div_le_iff₀ hden]
  by_cases h3u : 1 ≤ 3 * u
  · nlinarith [sq_nonneg B_norm]
  · push Not at h3u
    have hexp : 1 - 3 * u ≤ Real.exp (-3 * u) := by
      have := Real.add_one_le_exp (-3 * u); linarith
    have h1 : B_norm ^ 2 * (1 - 3 * u) ≤ B_norm ^ 2 * Real.exp (-3 * u) :=
      mul_le_mul_of_nonneg_left hexp (sq_nonneg B_norm)
    linarith

/-- Lower Riemann sum for the equal-sign branch integral on `UnitAddCircle`:
`0.0138 < ∫ t : UnitAddCircle, |cos(2 π t)|^2 / (128 * (p(t) * c_x(t)^3 + 1/54) + 3 * |cos(2 π t)|^2)`. -/
private lemma equal_sign_circle_integral_gt :
    (138 : ℝ) / 10000 <
      ∫ t : UnitAddCircle,
        let z : ℂ := (AddCircle.toCircle t : ℂ)
        let p : ℝ := ‖(1 : ℂ) + z‖ / 4
        let B2 : ℝ := (‖(1 : ℂ) + z ^ 2‖ / 2) ^ 2
        B2 / (128 * (p * (√(1 + p ^ 2)) ^ 3 + 1 / 54) + 3 * B2) := by
  let f : UnitAddCircle → ℝ := fun t =>
    let z : ℂ := (AddCircle.toCircle t : ℂ)
    let p : ℝ := ‖(1 : ℂ) + z‖ / 4
    let B2 : ℝ := (‖(1 : ℂ) + z ^ 2‖ / 2) ^ 2
    B2 / (128 * (p * (√(1 + p ^ 2)) ^ 3 + 1 / 54) + 3 * B2)
  change (138 : ℝ) / 10000 < ∫ t : UnitAddCircle, f t
  change (138 : ℝ) / 10000 < ∫ t : AddCircle (1 : ℝ), f t ∂AddCircle.haarAddCircle
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ))]
  simp only [zero_add, smul_eq_mul, inv_one, one_mul]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  -- Express `f (θ : UnitAddCircle)` in terms of `s = π / 2 - π θ` for `θ ∈ [0, 1]`.
  have hpt_trig : ∀ θ : ℝ,
      let p : ℝ := |Real.cos (π * θ)| / 2
      let B2 : ℝ := (Real.cos (2 * π * θ)) ^ 2
      f (θ : UnitAddCircle) = B2 / (128 * (p * (√(1 + p ^ 2)) ^ 3 + 1 / 54) + 3 * B2) := by
    intro θ
    dsimp only [f]
    have hnorm1 : ‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)‖ / 4 = |Real.cos (π * θ)| / 2 := by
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
    have hnorm2 : (‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ) ^ 2‖ / 2) ^ 2 =
        (Real.cos (2 * π * θ)) ^ 2 := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_natCast_mul]
      have harg : (2 : ℕ) * ((↑(2 * π / 1 * θ) : ℂ) * Complex.I) = (4 * π * θ : ℝ) * Complex.I := by
        push_cast; ring
      rw [harg]
      have hfac : (1 : ℂ) + Complex.exp ((4 * π * θ : ℝ) * Complex.I) =
          Complex.exp ((2 * π * θ : ℝ) * Complex.I) * ((2 * Real.cos (2 * π * θ) : ℝ) : ℂ) := by
        have hcosC : ((2 * Real.cos (2 * π * θ) : ℝ) : ℂ) =
            Complex.exp (((2 * π * θ : ℝ) : ℂ) * Complex.I) +
              Complex.exp (-(((2 * π * θ : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
            mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), neg_mul]
        rw [hcosC, mul_add, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : ((2 * π * θ : ℝ) : ℂ) * Complex.I + ((2 * π * θ : ℝ) : ℂ) * Complex.I =
            ((4 * π * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have h2 : ((2 * π * θ : ℝ) : ℂ) * Complex.I + -(((2 * π * θ : ℝ) : ℂ) * Complex.I) = 0 := by ring
        rw [h1, h2, Complex.exp_zero, add_comm]
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * |Real.cos (2 * π * θ)| / 2 = |Real.cos (2 * π * θ)| := by ring
      rw [h1, sq_abs]
    rw [hnorm1, hnorm2]
  -- Symmetry around `θ = 1 / 2`: `f (1 - θ) = f θ`, and substitute `s = π / 2 - π θ` on `[0, 1 / 2]`.
  let g_s : ℝ → ℝ := fun s =>
    let p : ℝ := Real.sin s / 2
    let B2 : ℝ := (Real.cos (2 * s)) ^ 2
    B2 / (128 * (p * (√(1 + p ^ 2)) ^ 3 + 1 / 54) + 3 * B2)
  have hf_cont : Continuous (fun θ : ℝ => f (θ : UnitAddCircle)) := by
    have h1 : Continuous (fun θ : ℝ => (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)) :=
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle).comp continuous_quotient_mk'
    have hp_c : Continuous (fun θ : ℝ => ‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)‖ / 4) :=
      ((continuous_const.add h1).norm).div_const 4
    have hB_c : Continuous (fun θ : ℝ => (‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ) ^ 2‖ / 2) ^ 2) :=
      (((continuous_const.add (h1.pow 2)).norm).div_const 2).pow 2
    have hden_c : Continuous (fun θ : ℝ =>
        128 * (‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)‖ / 4 *
          (√(1 + (‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)‖ / 4) ^ 2)) ^ 3 + 1 / 54) +
        3 * (‖(1 : ℂ) + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ) ^ 2‖ / 2) ^ 2) :=
      (continuous_const.mul ((hp_c.mul ((Real.continuous_sqrt.comp (continuous_const.add (hp_c.pow 2))).pow 3)).add
        continuous_const)).add (continuous_const.mul hB_c)
    exact hB_c.div hden_c fun θ => by positivity
  have hsymm : ∀ θ : ℝ, f ((1 - θ : ℝ) : UnitAddCircle) = f (θ : UnitAddCircle) := fun θ => by
    rw [hpt_trig, hpt_trig]
    have h1 : |Real.cos (π * (1 - θ))| = |Real.cos (π * θ)| := by
      rw [show π * (1 - θ) = π - π * θ by ring, Real.cos_pi_sub, abs_neg]
    have h2 : (Real.cos (2 * π * (1 - θ))) ^ 2 = (Real.cos (2 * π * θ)) ^ 2 := by
      rw [show 2 * π * (1 - θ) = 2 * π - 2 * π * θ by ring, Real.cos_two_pi_sub]
    rw [h1, h2]
  have hsplit_half : (∫ θ in (0 : ℝ)..1, f (θ : UnitAddCircle)) =
      2 * ∫ θ in (0 : ℝ)..(1 / 2), f (θ : UnitAddCircle) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (1 / 2)) (hf_cont.intervalIntegrable (1 / 2) 1)]
    have h2 : (∫ θ in (1 / 2 : ℝ)..1, f (θ : UnitAddCircle)) =
        ∫ θ in (0 : ℝ)..(1 / 2), f (θ : UnitAddCircle) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun θ : ℝ => f (θ : UnitAddCircle)) (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      simp only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ => hsymm θ
    linarith
  have hto_gs : (∫ θ in (0 : ℝ)..(1 / 2), f (θ : UnitAddCircle)) =
      (1 / π) * ∫ s in (0 : ℝ)..(π / 2), g_s s := by
    have hsub := intervalIntegral.integral_comp_sub_left g_s (π / 2)
      (a := (0 : ℝ)) (b := (π / 2))
    simp only [sub_zero, sub_self] at hsub
    have hsub2 := intervalIntegral.integral_comp_mul_left (fun x : ℝ => g_s (π / 2 - x))
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) pi_ne_zero
    simp only [mul_zero, show π * (1 / 2 : ℝ) = π / 2 by ring, smul_eq_mul] at hsub2
    rw [hsub] at hsub2
    rw [show (1 : ℝ) / π = π⁻¹ from one_div π, ← hsub2]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
    rw [hpt_trig θ]
    dsimp only [g_s]
    have h1 : Real.sin (π / 2 - π * θ) = |Real.cos (π * θ)| := by
      rw [Real.sin_pi_div_two_sub]
      exact (abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩)).symm
    have h2 : (Real.cos (2 * (π / 2 - π * θ))) ^ 2 = (Real.cos (2 * π * θ)) ^ 2 := by
      rw [show 2 * (π / 2 - π * θ) = π - 2 * π * θ by ring, Real.cos_pi_sub, neg_sq]
    rw [h1, h2]
  rw [hsplit_half, hto_gs]
  -- Restrict `[0, π / 2]` to `[0, 1 / 2]` and evaluate the 12-term lower Riemann sum!
  have hgs_contOn : ContinuousOn g_s (Set.Icc (0 : ℝ) (π / 2)) := by
    have hp_c : Continuous (fun s : ℝ => Real.sin s / 2) := Real.continuous_sin.div_const 2
    have hB_c : Continuous (fun s : ℝ => (Real.cos (2 * s)) ^ 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
    have hden_c : Continuous (fun s : ℝ =>
        128 * (Real.sin s / 2 * (√(1 + (Real.sin s / 2) ^ 2)) ^ 3 + 1 / 54) + 3 * (Real.cos (2 * s)) ^ 2) :=
      (continuous_const.mul ((hp_c.mul ((Real.continuous_sqrt.comp (continuous_const.add (hp_c.pow 2))).pow 3)).add
        continuous_const)).add (continuous_const.mul hB_c)
    refine hB_c.continuousOn.div hden_c.continuousOn fun s hs => ?_
    have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, pi_pos])
    have hpos : 0 < 128 * (Real.sin s / 2 * (√(1 + (Real.sin s / 2) ^ 2)) ^ 3 + 1 / 54) +
        3 * (Real.cos (2 * s)) ^ 2 := by positivity
    exact hpos.ne'
  have hgs_nn : ∀ s ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ g_s s := fun s hs => by
    have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, pi_pos])
    dsimp only [g_s]; positivity
  have hhalf_le_pi2 : (1 / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hint_0_half : IntervalIntegrable g_s volume (0 : ℝ) (1 / 2) :=
    (hgs_contOn.mono (fun s hs => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      exact ⟨hs.1, hs.2.trans hhalf_le_pi2⟩)).intervalIntegrable
  have hint_half_pi2 : IntervalIntegrable g_s volume (1 / 2) (π / 2) :=
    (hgs_contOn.mono (fun s hs => by
      rw [Set.uIcc_of_le hhalf_le_pi2] at hs
      exact ⟨by linarith [hs.1], hs.2⟩)).intervalIntegrable
  have hrestrict : (∫ s in (0 : ℝ)..(1 / 2), g_s s) ≤ ∫ s in (0 : ℝ)..(π / 2), g_s s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_half hint_half_pi2]
    have hnn_tail : 0 ≤ ∫ s in (1 / 2 : ℝ)..(π / 2), g_s s :=
      intervalIntegral.integral_nonneg hhalf_le_pi2 fun s hs => hgs_nn s ⟨by linarith [hs.1], hs.2⟩
    linarith
  -- Pointwise lower bound on `[(j - 1) / 24, j / 24]` for `j ∈ Icc 1 12`.
  have hcos_lower : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => by
    have h := Real.one_sub_sq_div_two_le_cos (x := x)
    exact h
  have hsub_lower : ∀ j ∈ Finset.Icc (1 : ℕ) 12,
      (1 / 24 : ℝ) * (((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
          (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
            3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2)) ≤
        ∫ s in (((j - 1 : ℕ) : ℝ) / 24)..((j : ℝ) / 24), g_s s := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj12 : j ≤ 12 := (Finset.mem_Icc.mp hj).2
    have ha_le_b : (((j - 1 : ℕ) : ℝ) / 24) ≤ (j : ℝ) / 24 := by
      have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
      linarith
    have hb_le_half : (j : ℝ) / 24 ≤ 1 / 2 := by
      have : (j : ℝ) ≤ 12 := by exact_mod_cast hj12
      linarith
    have hlen : (j : ℝ) / 24 - ((j - 1 : ℕ) : ℝ) / 24 = 1 / 24 := by
      have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hj1
      rw [this]; ring
    set c_j : ℝ := ((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
        (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
          3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2)
    have hconst : (1 / 24 : ℝ) * c_j = ∫ _ in (((j - 1 : ℕ) : ℝ) / 24)..((j : ℝ) / 24), c_j := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [hconst]
    refine intervalIntegral.integral_mono_on ha_le_b intervalIntegrable_const
      ((hgs_contOn.mono fun s hs => by
        rw [Set.uIcc_of_le ha_le_b] at hs
        have h0 : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / 24 := by positivity
        exact ⟨h0.trans hs.1, hs.2.trans (hb_le_half.trans hhalf_le_pi2)⟩).intervalIntegrable)
      fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
    have hs_le_j : s ≤ (j : ℝ) / 24 := hs.2
    have hs_le_half : s ≤ 1 / 2 := hs_le_j.trans hb_le_half
    set p_s : ℝ := Real.sin s / 2
    have hp_nn : 0 ≤ p_s := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [pi_pos])) (by norm_num)
    have hp_le_v : p_s ≤ (j : ℝ) / 48 := by
      have hsin : Real.sin s ≤ s := Real.sin_le hs0
      dsimp only [p_s]; linarith
    have hp_le_half : p_s ≤ 1 / 2 := by
      have : (j : ℝ) / 48 ≤ 1 / 4 := by linarith
      linarith
    have hA_le : 128 * (p_s * (√(1 + p_s ^ 2)) ^ 3 + 1 / 54) ≤
        128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) := by
      have hcub := cosh_cube_le hp_nn hp_le_half
      have hv_nn : 0 ≤ (j : ℝ) / 48 := by positivity
      have h1 : p_s * (√(1 + p_s ^ 2)) ^ 3 ≤ p_s * (1 + (8 / 5) * p_s ^ 2) :=
        mul_le_mul_of_nonneg_left hcub hp_nn
      have h2 : p_s * (1 + (8 / 5) * p_s ^ 2) ≤ ((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) := by
        have hsq : p_s ^ 2 ≤ ((j : ℝ) / 48) ^ 2 := pow_le_pow_left₀ hp_nn hp_le_v 2
        nlinarith [hp_nn, hv_nn]
      linarith
    have hq_le : (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2 ≤ (Real.cos (2 * s)) ^ 2 := by
      have h1 : 0 ≤ 1 - 2 * ((j : ℝ) / 24) ^ 2 := by nlinarith [hb_le_half]
      have h2 : 1 - 2 * ((j : ℝ) / 24) ^ 2 ≤ 1 - 2 * s ^ 2 := by
        have : s ^ 2 ≤ ((j : ℝ) / 24) ^ 2 := pow_le_pow_left₀ hs0 hs_le_j 2
        linarith
      have h3 : 1 - 2 * s ^ 2 ≤ Real.cos (2 * s) := by
        have := hcos_lower (2 * s); linarith
      exact pow_le_pow_left₀ h1 (h2.trans h3) 2
    -- Monotonicity of `q / (A + 3 q)`: increasing in `q ≥ 0` and decreasing in `A > 0`!
    set A1 := 128 * (p_s * (√(1 + p_s ^ 2)) ^ 3 + 1 / 54)
    set A2 := 128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54)
    set q1 := (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2
    set q2 := (Real.cos (2 * s)) ^ 2
    have hA1_pos : 0 < A1 := by dsimp only [A1]; positivity
    have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
    have hd1 : 0 < A1 + 3 * q2 := by positivity
    have hd2 : 0 < A2 + 3 * q1 := by positivity
    change q1 / (A2 + 3 * q1) ≤ q2 / (A1 + 3 * q2)
    rw [div_le_div_iff₀ hd2 hd1]
    have hq1_nn : 0 ≤ q1 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hA_le hq1_nn, mul_le_mul_of_nonneg_left hq_le hA2_pos.le]
  -- Sum the 12 subintervals from `0` to `1 / 2`.
  have hsum_int : ∀ n : ℕ, n ≤ 12 →
      ∑ j ∈ Finset.Icc (1 : ℕ) n, (∫ s in (((j - 1 : ℕ) : ℝ) / 24)..((j : ℝ) / 24), g_s s) =
        ∫ s in (0 : ℝ)..((n : ℝ) / 24), g_s s := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk12
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih (by omega),
        show (k + 1 - 1 : ℕ) = k by omega]
      have hi1 : IntervalIntegrable g_s volume (0 : ℝ) ((k : ℝ) / 24) :=
        (hgs_contOn.mono fun s hs => by
          rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (k : ℝ) / 24)] at hs
          have hk_le : (k : ℝ) / 24 ≤ 1 / 2 := by
            have : (k : ℝ) ≤ 12 := by exact_mod_cast (by omega : k ≤ 12)
            linarith
          exact ⟨hs.1, hs.2.trans (hk_le.trans hhalf_le_pi2)⟩).intervalIntegrable
      have hi2 : IntervalIntegrable g_s volume ((k : ℝ) / 24) (((k + 1 : ℕ) : ℝ) / 24) :=
        (hgs_contOn.mono fun s hs => by
          have hle : (k : ℝ) / 24 ≤ ((k + 1 : ℕ) : ℝ) / 24 := by push_cast; linarith
          rw [Set.uIcc_of_le hle] at hs
          have hk1_le : ((k + 1 : ℕ) : ℝ) / 24 ≤ 1 / 2 := by
            have : ((k + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast hk12
            linarith
          exact ⟨le_trans (by positivity) hs.1, hs.2.trans (hk1_le.trans hhalf_le_pi2)⟩).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have h12_sum := hsum_int 12 le_rfl
  rw [show ((12 : ℕ) : ℝ) / 24 = 1 / 2 by norm_num] at h12_sum
  have hlower_int : (1 / 24 : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) 12,
        (((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
          (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
            3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2)) ≤
      ∫ s in (0 : ℝ)..(π / 2), g_s s := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hsub_lower).trans (h12_sum.le.trans hrestrict)
  -- Finally `2 / π ≥ 7 / 11` (since `π < 3.1416 < 22 / 7`), and apply `cosine_branch_sum_gt`!
  have h2pi_ge : (7 : ℝ) / 11 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]
    have hpi := Real.pi_lt_d4
    linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 12,
      (((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
        (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
          3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2)) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hfinal : (7 / (11 * 24 : ℝ)) * ∑ j ∈ Finset.Icc (1 : ℕ) 12,
        (((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
          (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
            3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2)) ≤
      2 * ((1 / π) * ∫ s in (0 : ℝ)..(π / 2), g_s s) := by
    have h1 : 2 * ((1 / π) * ∫ s in (0 : ℝ)..(π / 2), g_s s) = (2 / π) * ∫ s in (0 : ℝ)..(π / 2), g_s s := by ring
    rw [h1]
    have h2 : (7 / (11 * 24 : ℝ)) * ∑ j ∈ Finset.Icc (1 : ℕ) 12,
        (((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
          (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
            3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2)) =
        (7 / 11 : ℝ) * ((1 / 24 : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) 12,
        (((1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2) /
          (128 * (((j : ℝ) / 48) * (1 + (8 / 5) * ((j : ℝ) / 48) ^ 2) + 1 / 54) +
            3 * (1 - 2 * ((j : ℝ) / 24) ^ 2) ^ 2))) := by ring
    rw [h2]
    exact mul_le_mul h2pi_ge hlower_int (by positivity) (by positivity)
  exact cosine_branch_sum_gt.trans_le hfinal

/-- **Draft 27 Section 5.2 (`first_limit_second.tex`)**:
Combines `discrete_test_multivar` with the equal-sign contradiction via
`FirstLimit.cosine_branch_sum_gt` to establish opposite signs:
`2 • (F_{2j} - G_{2j} - d * G_j) = (d^2 + ε * b_1^2 - ε * b_2^2) * A` with `|ε| = 1`. -/
theorem second_coeff_structure {m j : ℕ} (hj : 1 ≤ j)
    {F G : Laurent (Index (m + 1))}
    (hF0 : F ≠ 0)
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖)
    (hlog : logMeasure F ≤ Real.log rho)
    (hA0 : layer F 0 ≠ 0)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    {v₁ v₂ : Index m} {s₁ s₂ : ℤ}
    (hv12 : v₁ ≠ v₂) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1)
    (hD_eq : layer F j - layer G j =
      (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer F 0)
    (hinter : ∀ k, 1 ≤ k → k < j →
      layer F (j + k) - layer G (j + k) -
        (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer G k = 0)
    (hufn_int : Integrable (fun y : Torus m =>
      (fiberLog F y - Real.log ‖torusEval (layer F 0) y‖) -
        Real.arsinh (‖torusEval (layer F j - layer G j) y‖ /
          (4 * ‖torusEval (layer F 0) y‖))) volume)
    (hufn_nn : ∀ᵐ y : Torus m,
      0 ≤ (fiberLog F y - Real.log ‖torusEval (layer F 0) y‖) -
        Real.arsinh (‖torusEval (layer F j - layer G j) y‖ /
          (4 * ‖torusEval (layer F 0) y‖)))
    (hslack : logMeasure (layer F 0) +
      (∫ y : Torus m,
        ((fiberLog F y - Real.log ‖torusEval (layer F 0) y‖) -
          Real.arsinh (‖torusEval (layer F j - layer G j) y‖ /
            (4 * ‖torusEval (layer F 0) y‖)))) < (13 : ℝ) / 1000) :
    ∃ ε : ℤ, |ε| = 1 ∧
      (2 : ℤ) • (layer F (2 * j) - layer G (2 * j) -
        (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer G j) =
      ((AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) ^ 2 +
        AddMonoidAlgebra.single (v₁ + v₁) ε + AddMonoidAlgebra.single (v₂ + v₂) (-ε)) * layer F 0 := by
  set A := layer F 0
  set d_laur : Laurent (Index m) := AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂
  set R_2j : Laurent (Index m) := layer F (2 * j) - layer G (2 * j) - d_laur * layer G j
  let u_fn : Torus m → ℝ := fun y =>
    (fiberLog F y - Real.log ‖torusEval A y‖) -
      Real.arsinh (‖torusEval (layer F j - layer G j) y‖ / (4 * ‖torusEval A y‖))
  have hΔ_nn : 0 ≤ ∫ y : Torus m, u_fn y := MeasureTheory.integral_nonneg_of_ae hufn_nn
  have hA_lt_log2 : logMeasure A < Real.log 2 := by
    have hlog2 : (13 : ℝ) / 1000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  obtain ⟨ε, η, hε, hη, hid⟩ :=
    discrete_test_multivar hj hF0 hF_nn hG_nn hnorm_eq hlog hA0 heq_lt hv12 hs₁ hs₂ hD_eq hinter hA_lt_log2
  by_cases hopp : η = -ε
  · exact ⟨ε, hε, by rw [← hopp]; exact hid⟩
  · -- Then `η = ε`, contradicting `hslack` via `equal_sign_circle_integral_gt`!
    exfalso
    have heq_sign : η = ε := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with h1 | h1 <;>
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hη with h2 | h2 <;>
      omega
    rw [heq_sign] at hid
    have hA_ae := (log_integrable hA0).2
    have hd_ne0 : d_laur ≠ 0 := by
      intro h0
      have hc := congrArg (fun R : Laurent (Index m) => R.coeff v₁) h0
      change (Finsupp.single v₁ s₁ + Finsupp.single v₂ s₂ : Index m →₀ ℤ) v₁ = (0 : Index m →₀ ℤ) v₁ at hc
      rw [add_apply, Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl,
        ite_eq_right hv12, add_zero, zero_apply] at hc
      rw [hc, abs_zero] at hs₁; norm_num at hs₁
    have hd_ae := (log_integrable hd_ne0).2
    let c0 : ℂ := ((s₁ * s₂ : ℤ) : ℂ)
    have hs1_sq : (s₁ : ℂ) * (s₁ : ℂ) = 1 := by
      have : s₁ * s₁ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₁ with h | h <;> simp [h]
      exact_mod_cast this
    have hc0_norm : ‖c0‖ = 1 := by
      dsimp only [c0]; rw [Complex.norm_intCast]; push_cast; rw [abs_mul]
      have h1 : |(s₁ : ℝ)| = 1 := by exact_mod_cast hs₁
      have h2 : |(s₂ : ℝ)| = 1 := by exact_mod_cast hs₂
      rw [h1, h2, mul_one]
    let g_circ : ℂ → ℝ := fun z =>
      let p : ℝ := ‖(1 : ℂ) + z‖ / 4
      let B2 : ℝ := (‖(1 : ℂ) + z ^ 2‖ / 2) ^ 2
      B2 / (128 * (p * (√(1 + p ^ 2)) ^ 3 + 1 / 54) + 3 * B2)
    have hg_cont : Continuous g_circ := by
      have hp_c : Continuous (fun z : ℂ => ‖(1 : ℂ) + z‖ / 4) :=
        ((continuous_const.add continuous_id).norm).div_const 4
      have hB_c : Continuous (fun z : ℂ => (‖(1 : ℂ) + z ^ 2‖ / 2) ^ 2) :=
        (((continuous_const.add (continuous_id.pow 2)).norm).div_const 2).pow 2
      have hden_c : Continuous (fun z : ℂ =>
          128 * ((‖(1 : ℂ) + z‖ / 4) * (√(1 + (‖(1 : ℂ) + z‖ / 4) ^ 2)) ^ 3 + 1 / 54) +
          3 * (‖(1 : ℂ) + z ^ 2‖ / 2) ^ 2) :=
        (continuous_const.mul ((hp_c.mul ((Real.continuous_sqrt.comp (continuous_const.add (hp_c.pow 2))).pow 3)).add
          continuous_const)).add (continuous_const.mul hB_c)
      exact hB_c.div hden_c fun z => by positivity
    -- Pointwise a.e. lower bound `g_circ (c0 * charF (v₂ - v₁) y) ≤ u_fn y`.
    have hpt : ∀ᵐ y : Torus m, g_circ (c0 * charF (v₂ - v₁) y) ≤ u_fn y := by
      filter_upwards [hA_ae, hd_ae, hufn_nn] with y hyA hyd hyu
      have hA_ne : torusEval A y ≠ 0 := norm_ne_zero_iff.mp hyA
      have hA_pos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr hA_ne
      have hd_ne : torusEval d_laur y ≠ 0 := norm_ne_zero_iff.mp hyd
      set P := fiberPoly F y
      set Q := fiberPoly G y
      have hP0 : P.coeff 0 ≠ 0 := by rwa [fiberPoly_coeff hF_nn y 0]
      have hPQ_lt : ∀ i < j, P.coeff i = Q.coeff i := fun i hi => by
        rw [fiberPoly_coeff hF_nn y i, fiberPoly_coeff hG_nn y i, heq_lt i hi]
      have hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖ := fun z hz =>
        fiberPoly_eval_norm_eq hF_nn hG_nn hnorm_eq y hz
      have hd_poly : P.coeff j - Q.coeff j = P.coeff 0 * torusEval d_laur y := by
        rw [fiberPoly_coeff hF_nn y j, fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
        have h1 : torusEval (layer F j) y - torusEval (layer G j) y = torusEval (layer F j - layer G j) y := by
          rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_sub]
        rw [h1, hD_eq, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply, mul_comm]
      have hinter_poly : ∀ i, 1 ≤ i → i < j →
          P.coeff (j + i) - Q.coeff (j + i) - torusEval d_laur y * Q.coeff i = 0 := by
        intro i hi1 hij
        rw [fiberPoly_coeff hF_nn y (j + i), fiberPoly_coeff hG_nn y (j + i), fiberPoly_coeff hG_nn y i]
        have hev := congrArg (fun L => torusEval L y) (hinter i hi1 hij)
        simp only [← evalHom_apply, map_sub, map_mul, map_zero] at hev
        simpa only [evalHom_apply] using hev
      let B_val : ℂ := ((ε : ℂ) / 2) * (charF (v₁ + v₁) y + charF (v₂ + v₂) y)
      have hB_poly : P.coeff (2 * j) - Q.coeff (2 * j) - torusEval d_laur y * Q.coeff j =
          P.coeff 0 * (B_val + (torusEval d_laur y) ^ 2 / 2) := by
        rw [fiberPoly_coeff hF_nn y (2 * j), fiberPoly_coeff hG_nn y (2 * j),
          fiberPoly_coeff hG_nn y j, fiberPoly_coeff hF_nn y 0]
        have hev := congrArg (fun L => torusEval L y) hid
        simp only [← evalHom_apply, zsmul_eq_mul, map_mul, map_add, map_sub, map_pow, map_intCast] at hev
        simp only [evalHom_apply, torusEval_single] at hev
        have hd_ev : torusEval d_laur y = (s₁ : ℂ) * charF v₁ y + (s₂ : ℂ) * charF v₂ y := by
          dsimp only [d_laur]
          rw [← evalHom_apply, map_add, evalHom_apply, evalHom_apply, torusEval_single, torusEval_single]
        rw [hd_ev]
        dsimp only [B_val]
        push_cast at hev
        linear_combination hev / 2
      -- Match `p` and `‖B_val‖` with `z = c0 * charF (v₂ - v₁) y`.
      set z : ℂ := c0 * charF (v₂ - v₁) y
      have hp_eq : ‖torusEval d_laur y‖ / 4 = ‖(1 : ℂ) + z‖ / 4 := by
        congr 1
        have hd_ev : torusEval d_laur y =
            (s₁ : ℂ) * charF v₁ y + (s₂ : ℂ) * charF v₂ y := by
          dsimp only [d_laur]; rw [← evalHom_apply, map_add, evalHom_apply, evalHom_apply,
            torusEval_single, torusEval_single]
        have hch : charF v₁ y * charF (v₂ - v₁) y = charF v₂ y := by
          rw [← char_add, add_comm v₁, sub_add_cancel]
        have hfac : (s₁ : ℂ) * charF v₁ y + (s₂ : ℂ) * charF v₂ y =
            ((s₁ : ℂ) * charF v₁ y) * ((1 : ℂ) + z) := by
          rw [mul_add, mul_one]; congr 1; dsimp only [z, c0]; push_cast
          calc (s₂ : ℂ) * charF v₂ y
              = ((s₁ : ℂ) * (s₁ : ℂ)) * (s₂ : ℂ) * (charF v₁ y * charF (v₂ - v₁) y) := by
                rw [hs1_sq, one_mul, hch]
            _ = (s₁ : ℂ) * charF v₁ y * ((s₁ : ℂ) * (s₂ : ℂ) * charF (v₂ - v₁) y) := by ring
        have hs1n : ‖(s₁ : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hs₁
        rw [hd_ev, hfac, norm_mul, norm_mul, hs1n, char_norm, one_mul, one_mul]
      have hp_le : ‖torusEval d_laur y‖ / 4 ≤ 1 / 2 := by
        rw [hp_eq]
        have h1 : ‖(1 : ℂ) + z‖ ≤ 2 := by
          calc ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
            _ = 2 := by rw [norm_one, show ‖z‖ = 1 by dsimp only [z]; rw [norm_mul, hc0_norm, char_norm, mul_one]]; norm_num
        linarith
      have hB_norm : ‖B_val‖ = ‖(1 : ℂ) + z ^ 2‖ / 2 := by
        have hc0_sq : c0 ^ 2 = 1 := by
          have : (s₁ * s₂) * (s₁ * s₂) = 1 := by
            have h1 : s₁ * s₁ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₁ with h | h <;> simp [h]
            have h2 : s₂ * s₂ = 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₂ with h | h <;> simp [h]
            nlinarith
          dsimp only [c0]; rw [sq]; exact_mod_cast this
        have hch2 : charF (v₁ + v₁) y * z ^ 2 = charF (v₂ + v₂) y := by
          dsimp only [z]
          rw [mul_pow, hc0_sq, one_mul, sq, ← char_add, ← char_add]
          rw [add_add_add_comm, add_comm v₁ (v₂ - v₁), sub_add_cancel]
        have hfac : B_val = (((ε : ℂ) * charF (v₁ + v₁) y) / 2) * ((1 : ℂ) + z ^ 2) := by
          dsimp only [B_val]
          rw [← hch2]; ring
        have hεn : ‖(ε : ℂ)‖ = 1 := by rw [Complex.norm_intCast]; exact_mod_cast hε
        rw [hfac, norm_mul, norm_div, norm_mul, hεn, char_norm, Complex.norm_ofNat]; ring
      have hsoft := fiber_second_coeff_soft_bound hj hP0 hPQ_lt hPQ_norm hd_poly hd_ne hp_le
        hinter_poly hB_poly
      have hP0_eq : ‖P.coeff 0‖ = ‖torusEval A y‖ := by rw [fiberPoly_coeff hF_nn y 0]
      have hD_norm : ‖torusEval (layer F j - layer G j) y‖ / (4 * ‖torusEval A y‖) =
          ‖torusEval d_laur y‖ / 4 := by
        rw [hD_eq, ← evalHom_apply, map_mul, evalHom_apply, evalHom_apply, norm_mul]
        field_simp [hA_pos.ne']
      have hu_match : Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖ -
          Real.arsinh (‖torusEval d_laur y‖ / 4) = u_fn y := by
        dsimp only [u_fn, fiberLog]; rw [hP0_eq, hD_norm]
      dsimp only at hsoft
      rw [hu_match, hp_eq, hB_norm] at hsoft
      have hM_pos : 0 < 128 * ((‖(1 : ℂ) + z‖ / 4) * (√(1 + (‖(1 : ℂ) + z‖ / 4) ^ 2)) ^ 3 + 1 / 54) := by
        positivity
      have hsoft' : ((‖(1 : ℂ) + z ^ 2‖ / 2) ^ 2) * Real.exp (-3 * u_fn y) ≤
          (128 * ((‖(1 : ℂ) + z‖ / 4) * (√(1 + (‖(1 : ℂ) + z‖ / 4) ^ 2)) ^ 3 + 1 / 54)) * u_fn y := by
        linarith
      exact u_lower_of_soft hyu hM_pos hsoft'
    have hg_int : Integrable (fun y : Torus m => g_circ (c0 * charF (v₂ - v₁) y)) volume :=
      (hg_cont.comp (continuous_const.mul (charF (v₂ - v₁)).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := MeasureTheory.integral_mono_ae hg_int hufn_int hpt
    have hpush := integral_comp_charF_eq (g := g_circ) (sub_ne_zero.mpr hv12.symm) hc0_norm hg_cont
    rw [hpush] at hmono
    have hgt := equal_sign_circle_integral_gt
    have hA_nn : 0 ≤ logMeasure A := logMeasure_nonneg hA0
    linarith

end FirstLimit
