module

public import Boyd.Entropy.DigitTails

@[expose] public section

open ProbabilityTheory MeasureTheory Real Finset Filter
open scoped NNReal
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex 75–76. Pointwise entropy and exponential estimates. -/
theorem negLog_le_sqrt {p : ℝ} (hp : 0 ≤ p) : negMulLog p ≤ √p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  let x := √p
  have hx : 0 < x := sqrt_pos.mpr h
  have hh := log_le_sub_one_of_pos (show 0 < 1/(2*x) by positivity)
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) hx.ne'] at hh
  have hb : -log x ≤ 1/(2*x) := by linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
  have he : p = x^2 := (sq_sqrt hp).symm
  change negMulLog p ≤ x
  rw [he]
  simp only [negMulLog_def,log_pow]
  norm_num
  have hc := (le_div_iff₀ (by positivity : 0 < 2*x)).mp hb
  nlinarith [mul_le_mul_of_nonneg_left hc hx.le]

theorem exp_inverse_sq {x : ℝ} (hx : 0 < x) : exp (-x) ≤ (x^2)⁻¹ := by
  have he : x ≤ exp (x/2) := by
    have h := add_one_le_exp (x/2-1)
    have h' := mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos (x/2-1)).le
    rw [← exp_add,show 1+(x/2-1)=x/2 by ring] at h'
    linarith
  rw [exp_neg]
  apply inv_anti₀ (by positivity)
  simpa only [sq, ← exp_add, add_halves] using pow_le_pow_left₀ hx.le he 2

def bump (v : ℝ) (k : ℕ) := exp (-((k:ℝ)^2)/(64*v))

theorem bump_bound {v : ℝ} (hv : 0 < v) {k : ℕ} (hk : 1 ≤ k) :
    bump v k ≤ 4096 * min v (v^2) * (1 / (k:ℝ)^2) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h0 : 0 < (k:ℝ) := by linarith
  let x := (k:ℝ)^2/(64*v)
  have hx : 0 < x := by unfold x; positivity
  have h : bump v k = exp (-x) := by unfold bump x;rw [neg_div]
  rw [h]
  rcases le_total v (v^2) with hi|hi
  · rw [min_eq_left hi,exp_neg]
    have hl : x ≤ exp x := by linarith [add_one_le_exp x]
    apply (inv_anti₀ hx hl).trans
    unfold x
    field_simp
    linarith
  · rw [min_eq_right hi]
    apply (exp_inverse_sq hx).trans
    unfold x
    field_simp
    nlinarith

theorem invsq_sum (n : ℕ) : ∑ k ∈ range n, 1 / ((k:ℝ)+1)^2 ≤ 2 := by
  suffices ∑ k ∈ range n, 1 / ((k:ℝ)+1)^2 ≤ 2 - 2 / (n+1:ℝ) by
    exact this.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hh : 1/((n:ℝ)+1)^2 ≤ 2/(n+1:ℝ) - 2/(n+1+1:ℝ) := by
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith

theorem bump_sum {v : ℝ} (hv : 0 < v) (n : ℕ) :
    6 * ∑ k ∈ range n, bump v (k+1) ≤ 10^5 * min v (v^2) := by
  have h := sum_le_sum (s:=range n) (fun k _ => bump_bound hv (Nat.succ_pos k))
  simp only [Nat.cast_succ,← mul_sum] at h
  have hp : 0 ≤ min v (v^2) := le_min hv.le (sq_nonneg _)
  simp only [Nat.succ_eq_add_one] at h
  linarith [mul_le_mul_of_nonneg_left (invsq_sum n) hp]

end Manuscript.D23
