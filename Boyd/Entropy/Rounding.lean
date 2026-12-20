module

public import Boyd.Entropy.LargeVariance
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open ProbabilityTheory MeasureTheory Real Filter Finset
noncomputable section
namespace Manuscript.D23

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype ι]

omit [IsProbabilityMeasure μ] in
theorem finite_digits (a : ι → ℝ) (X : ι → Ω → ℝ) {M : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M) :
    ∃ S : Finset ℤ, ∀ᵐ ω ∂μ, digit (linear a X ω) ∈ S := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(∑ i, |a i| * M)+1)
  refine ⟨Icc (-(n:ℤ)) (n:ℤ),?_⟩
  filter_upwards [ae_all_iff.mpr hb] with ω hw
  have he : |linear a X ω| ≤ ∑ i, |a i| * M := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
  have hh := abs_le.mp (digit_error (linear a X ω))
  rw [mem_Icc,← Int.cast_le (R:=ℝ),← Int.cast_le (R:=ℝ)]
  push_cast
  constructor <;> linarith [abs_le.mp he]

theorem linear_second (a : ι → ℝ) (X : ι → Ω → ℝ) {M : ℝ}
    (hm : ∀ i, Measurable (X i)) (hc : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M) (hi : iIndepFun X μ) :
    Integrable (fun ω => linear a X ω ^ 2) μ ∧
      ∫ ω, linear a X ω ^ 2 ∂μ ≤ varianceProxy M a := by
  classical
  let Z (i : ι) (ω : Ω) := a i * X i ω
  have hz (i : ι) : Measurable (Z i) := measurable_const.mul (hm i)
  have h0 (i : ι) : ∫ ω, Z i ω ∂μ = 0 := by
    unfold Z
    rw [integral_const_mul,hc,mul_zero]
  have h1 (i : ι) : ∀ᵐ ω ∂μ, |Z i ω| ≤ |a i| * M := by
    filter_upwards [hb i] with ω hw
    unfold Z
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have h2 (i j : ι) : Integrable (fun ω => Z i ω * Z j ω) μ := by
    apply (integrable_const (|a i| * M*(|a j| * M))).mono' ((hz i).mul (hz j)).aestronglyMeasurable
    filter_upwards [h1 i,h1 j] with ω hi' hj'
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul hi' hj' (abs_nonneg _) ((abs_nonneg _).trans hi')
  have hind : iIndepFun Z μ := hi.comp (fun i x => a i*x) (by intro i; fun_prop)
  have h3 (i j : ι) : ∫ ω, Z i ω * Z j ω ∂μ ≤ if i = j then M^2 * (a i)^2 else 0 := by
    split_ifs with hh
    · subst j
      have hi' := integral_mono_ae (h2 i i) (integrable_const (M^2 * (a i)^2))
        ((h1 i).mono (fun ω hw => by
          have hv := pow_le_pow_left₀ (abs_nonneg _) hw 2
          rw [sq_abs,mul_pow |a i|,sq_abs] at hv
          nlinarith))
      simpa using hi'
    · have he := (hind.indepFun hh).integral_mul_eq_mul_integral
        (hz i).aestronglyMeasurable (hz j).aestronglyMeasurable
      rw [h0,h0,zero_mul] at he
      exact he.le
  have eq : (fun ω => linear a X ω^2) = fun ω => ∑ i, ∑ j, Z i ω*Z j ω := by
    funext ω
    simp only [linear,sq,Z,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
  rw [eq]
  have hi' := fun i (_ : i ∈ univ) => integrable_finsetSum univ (fun j _ => h2 i j)
  refine ⟨integrable_finsetSum univ hi',?_⟩
  rw [integral_finsetSum univ hi',varianceProxy,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [integral_finsetSum univ (fun j _ => h2 i j)]
  simpa using (sum_le_sum (s:=univ) fun j _ => h3 i j)

/-- Draft 23, equation (round). Both estimates with the printed constants. -/
theorem rounding (a : ι → ℝ) (X : ι → Ω → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, Measurable (X i)) (hc : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M) (hi : iIndepFun X μ) :
    let v := varianceProxy M a
    let Y := digit ∘ linear a X
    ent μ Y ≤ log (20*(1+√v)) ∧ ent μ Y ≤ 10^5 * min v (v^2) := by
  have hz : Measurable (linear a X) := by unfold linear; fun_prop
  obtain ⟨S,hS⟩ := finite_digits a X hb
  obtain ⟨hI,he⟩ := linear_second a X hm hc hb hi
  exact ⟨large_entropy (proxy_nonneg M a) hz hI he hS,
    small_entropy hz (bounded_mgf a X hM hm hc hb hi)⟩

end Manuscript.D23
