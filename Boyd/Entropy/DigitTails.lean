module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open ProbabilityTheory MeasureTheory Real Finset Filter
open scoped NNReal
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex 69–76. The original rounding rule and variance proxy. -/
def digit (z : ℝ) : ℤ := ⌊2*z + 1/2⌋

theorem digit_error (z : ℝ) : |(digit z:ℝ) - 2*z| ≤ 1/2 := by
  unfold digit
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (2*z+1/2),Int.lt_floor_add_one (2*z+1/2)]

theorem same_digit {x y : ℝ} (h : digit x = digit y) : |x-y| ≤ 1/2 := by
  have hx := abs_le.mp (digit_error x)
  have hy := abs_le.mp (digit_error y)
  rw [h] at hx
  rw [abs_le]
  constructor <;> linarith

theorem digit_sq (z : ℝ) : (digit z:ℝ)^2 ≤ 8*z^2 + 1/2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (digit_error z) 2
  rw [sq_abs] at h
  nlinarith [sq_nonneg ((digit z:ℝ)-4*z)]

theorem threshold {z : ℝ} {k : ℝ} (hk : 1 ≤ k) (h : k ≤ |(digit z:ℝ)|) :
    k/4 ≤ z ∨ k/4 ≤ -z := by
  have hi := abs_le.mp (digit_error z)
  rcases le_total 0 (digit z:ℝ) with hn|hn
  · rw [abs_of_nonneg hn] at h
    left; linarith
  · rw [abs_of_nonpos hn] at h
    right; linarith

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype ι]
def linear (a : ι → ℝ) (X : ι → Ω → ℝ) (ω : Ω) := ∑ i, a i * X i ω
def varianceProxy (M : ℝ) (a : ι → ℝ) := M^2 * ∑ i, a i ^ 2

theorem proxy_nonneg (M : ℝ) (a : ι → ℝ) : 0 ≤ varianceProxy M a := by
  unfold varianceProxy
  positivity

theorem bounded_mgf (a : ι → ℝ) (X : ι → Ω → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, Measurable (X i)) (hc : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M) (hi : iIndepFun X μ) :
    HasSubgaussianMGF (linear a X) ⟨varianceProxy M a,proxy_nonneg M a⟩ μ := by
  have hi' := hi.comp (fun i x => a i*x) (by intro i; fun_prop)
  let c (i : ι) : ℝ≥0 := ⟨a i ^ 2,sq_nonneg _⟩ * ((‖M - -M‖₊ / 2) ^ 2)
  have he : ∑ i, c i = ⟨varianceProxy M a,proxy_nonneg M a⟩ := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    change (∑ i, (a i)^2 * (‖M - -M‖ / 2)^2) = M^2 * ∑ i, (a i)^2
    rw [← Finset.sum_mul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ M - -M)]
    ring

  rw [← he]
  apply HasSubgaussianMGF.sum_of_iIndepFun hi'
  intro i _
  have hX : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-M) M := (hb i).mono fun _ h => abs_le.mp h
  exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (hm i).aemeasurable hX (hc i)).const_mul (a i)

/-- The two-sided estimate in the proof of (round), with the exact 32. -/
theorem digit_tail {Z : Ω → ℝ} {v : ℝ≥0} (h : HasSubgaussianMGF Z v μ)
    {k : ℝ} (hk : 1 ≤ k) :
    μ.real {ω | k ≤ |(digit (Z ω):ℝ)|} ≤ 2 * exp (-k^2/(32*v)) := by
  have he : 0 ≤ k/4 := by linarith
  have hs : {ω | k ≤ |(digit (Z ω):ℝ)|} ⊆ {ω | k/4 ≤ Z ω} ∪ {ω | k/4 ≤ (-Z) ω} :=
    fun _ hh => threshold hk hh
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (h.measure_ge_le he) (h.neg.measure_ge_le he)).trans
  rw [← two_mul,show -(k/4)^2/(2*(v:ℝ)) = -k^2/(32*v) by ring]

end Manuscript.D23
