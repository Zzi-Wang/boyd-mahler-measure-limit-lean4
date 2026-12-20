module

public import Boyd.Sparse.Converse

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D26
open Manuscript.D23
variable {s : ℕ}

/-- Arbitrary-precision real even truncated majorant, refining `Manuscript.D23.majorant`. -/
theorem majorant_eps {P Q : Laurent (Index s)} (hp : P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Trig s, (∀ x, conj (u x) = u x) ∧ Herm u ∧
      (∀ x, ‖torusEval P x‖ ≤ exp (u x).re) ∧ (∀ x, ‖torusEval Q x‖ ≤ exp (u x).re) ∧
      (cf u 0).re ≤ height P Q + ε := by
  obtain ⟨n, hn⟩ := ((trunc_tends hp Q).eventually_lt_const
    (show height P Q < height P Q + ε by linarith)).exists
  let u : Trig s := ⟨fun x => (truncLog P Q n x : ℂ),
    Complex.continuous_ofReal.comp (trunc_cont P Q n)⟩
  have hb (x : Torus s) : joint P Q x ≤ exp (u x).re := by
    change joint P Q x ≤ exp ((truncLog P Q n x : ℂ).re)
    rw [Complex.ofReal_re, truncLog, exp_log (lt_max_of_lt_left (exp_pos _))]
    exact le_max_right _ _
  refine ⟨u, fun _ => Complex.conj_ofReal _, ?_, fun x => (le_max_left _ _).trans (hb x),
    fun x => (le_max_right _ _).trans (hb x), ?_⟩
  · intro x
    simp only [u, ContinuousMap.coe_mk, Complex.conj_ofReal, truncLog, joint_even]
  · rw [cf_zero]
    change (∫ x, (truncLog P Q n x : ℂ)).re ≤ _
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact hn.le

theorem stage_le_eps {u : Trig s} (hr : ∀ x, conj (u x) = u x)
    {P : Laurent (Index s)} (hp : ∀ x, ‖torusEval P x‖ ≤ exp (u x).re)
    {H : ℝ} (hh : (cf u 0).re ≤ H) (n : ℕ) (x : Torus s) :
    ‖torusEval P x‖ * ‖stage u n x‖ ≤ exp (H + stageError u n) := by
  apply le_trans (mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _))
  rw [stage, multiplier_norm (cube_pos _ _) hr, ← exp_add, exp_le_exp]
  have h := (Complex.re_le_norm _).trans ((u - meanOp (cube s n) u).norm_coe_le_norm x)
  rw [sub_apply, Complex.sub_re] at h
  unfold stageError
  linarith

/-- Arbitrary-precision outer multiplier with total L² energy at most `2 * exp(2 * (height P Q + ε))`. -/
theorem multiplier_energy_eps {P Q : Laurent (Index s)} (hp : P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Index s → ℝ, h 0 = 1 ∧ (∀ i < 0, h i = 0) ∧
      Summable (fun i => (act P h i) ^ 2) ∧ Summable (fun i => (act Q h i) ^ 2) ∧
      (∑' i, (act P h i) ^ 2) + (∑' i, (act Q h i) ^ 2) ≤ 2 * exp (2 * (height P Q + ε)) := by
  obtain ⟨u, hr, hs, hP, hQ, hu⟩ := majorant_eps hp hε
  obtain ⟨h, φ, hφ, h0, hn, hw, _⟩ := weak_multiplier hr hs
  have hδ : Tendsto (fun n => stageError u (φ n)) atTop (𝓝 0) := by
    simpa only [stageError, Function.comp_apply, sub_self, norm_zero] using
      ((fejer_tendsto u).comp hφ.tendsto_atTop).const_sub u |>.norm
  have hc := (hδ.const_add (height P Q + ε)).rexp
  rw [add_zero] at hc
  obtain ⟨hf, hf'⟩ := weak_product_bound P (fun n => stage u (φ n)) h hw _ _ hc
    (fun n => stage_le_eps hr hP hu (φ n))
  obtain ⟨hg, hg'⟩ := weak_product_bound Q (fun n => stage u (φ n)) h hw _ _ hc
    (fun n => stage_le_eps hr hQ hu (φ n))
  refine ⟨h, h0, hn, hf, hg, (add_le_add hf' hg').trans_eq ?_⟩
  rw [← two_mul, sq, ← exp_add, ← two_mul]

end Manuscript.D26
