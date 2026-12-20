module

public import Boyd.Entropy.Scales
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Real Finset
noncomputable section
namespace Manuscript.D23

def headCap (M K : ℝ) := log (20*(1+M*√K))

theorem head_pos {K M : ℝ} (hM : 0 ≤ M) : 0 ≤ headCap M K :=
  log_nonneg (by nlinarith [mul_nonneg hM (sqrt_nonneg K)])

theorem strict_comparison {K : ℝ} (hK : 1 ≤ K) {M : ℕ} (hm : M = alphabet K) :
    6/5 * headCap M K + 0.01 < 2*log (2*M+1:ℝ) := by
  have hk : 0 < K := by linarith
  have hl : (10:ℝ)^6*K^2 ≤ M := by rw [hm,alphabet];exact Nat.le_ceil _
  have hp : 1 ≤ (M:ℝ) := by nlinarith
  have h0 : 0 < (M:ℝ) := by linarith
  have ht : 1 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_three])
  have ht' := log_nonneg hK
  have hb := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have he : 1 ≤ (M:ℝ)*√K := one_le_mul_of_one_le_of_one_le hp (by
    nlinarith [sq_sqrt hk.le,sqrt_nonneg K])
  have hcmp : headCap M K ≤ log (10^2*((M:ℝ)*√K)) := by
    exact log_le_log (by positivity) (by linarith)
  rw [log_mul (by positivity) (by positivity),log_mul h0.ne' (by positivity),log_pow,log_sqrt hk.le] at hcmp
  norm_num only [Nat.cast_ofNat] at hcmp
  linarith [log_le_log h0 (show (M:ℝ) ≤ 2*M+1 by linarith)]

theorem outside_entropy {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : h ≤ 10^5 * min (x+y) ((x+y)^2)) :
    h ≤ 2*10^5*x + 4*10^5*y^2 := by
  rcases le_total y x with hl|hl
  · have hu := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    nlinarith [sq_nonneg y]
  · have hu := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3*y+x by linarith)]

theorem outside_sum {J : Type*} (S : Finset J) {n w : ℝ} (hn : 0 < n) (hw : 0 < w)
    (x y h : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (he : ∀ i ∈ S, h i ≤ 10^5 * min (x i+y i) ((x i+y i)^2))
    (h₁ : ∑ i ∈ S, x i ≤ n/10^8) (h₂ : ∑ i ∈ S, y i ≤ n*w)
    (h₃ : ∀ i ∈ S, y i ≤ 1/(10^9*w)) :
    ∑ i ∈ S, h i < 0.01*n := by
  have h4 := sum_le_sum (s:=S) fun i hi => outside_entropy (hx _) (hy _) (he i hi)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h4
  have h5 : (∑ i ∈ S, (y i)^2) ≤ n/10^9 := by
    calc
      _ ≤ ∑ i ∈ S, 1/(10^9*w)*y i := sum_le_sum fun i hi => by
        rw [sq];exact mul_le_mul_of_nonneg_right (h₃ i hi) (hy i)
      _ ≤ 1/(10^9*w)*(n*w) := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by field_simp
  linarith

end Manuscript.D23
