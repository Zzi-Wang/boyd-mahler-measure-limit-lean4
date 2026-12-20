module

public import Boyd.Entropy.GaussianComparison

@[expose] public section

open ProbabilityTheory MeasureTheory Real Filter Finset
noncomputable section
namespace Manuscript.D23

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem avg_atoms {Y : Ω → ℤ} (hm : Measurable Y) {S : Finset ℤ}
    (hs : ∀ᵐ ω ∂μ, Y ω ∈ S) (f : ℤ → ℝ) :
    Integrable (fun ω => f (Y ω)) μ ∧
    ∫ ω, f (Y ω) ∂μ = ∑ j ∈ S, atom μ Y j * f j := by
  let F (j : ℤ) := (Y ⁻¹' {j}).indicator (fun _ => f j)
  have hi (j : ℤ) (_ : j ∈ S) : Integrable (F j) μ :=
    (integrable_const _).indicator (hm (measurableSet_singleton _))
  have he : (fun ω => f (Y ω)) =ᵐ[μ] fun ω => ∑ j ∈ S, F j ω := by
    filter_upwards [hs] with ω hω
    rw [sum_eq_single_of_mem (Y ω) hω]
    · simp [F]
    intro j _ h
    simp [F,Ne.symm h]
  refine ⟨(integrable_finsetSum S hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum S hi]
  apply sum_congr rfl
  intro j _
  unfold F
  rw [integral_indicator (hm (measurableSet_singleton _)),setIntegral_const,smul_eq_mul]
  rfl

omit [IsProbabilityMeasure μ] in
theorem ent_sum {Y : Ω → ℤ} {S : Finset ℤ} (hs : ∀ᵐ ω ∂μ, Y ω ∈ S) :
    ent μ Y = ∑ j ∈ S, negMulLog (atom μ Y j) := by
  apply tsum_eq_sum
  intro i hi
  have he : {ω | Y ω = i} =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [hs] with ω hω
    simp [show Y ω ≠ i from fun h => hi (h ▸ hω)]
  rw [atom,measureReal_congr he,measureReal_empty,negMulLog_zero]

theorem gaussian_constant {v : ℝ} (hv : 0 ≤ v) :
    log (normalizer (1/(2*(8*v+7/12)))) + 1/2 ≤ log (20*(1+√v)) := by
  let b : ℝ := 1/(2*(8*v+7/12))
  have hb : 0 < b := by unfold b; positivity
  apply exp_le_exp.mp
  rw [exp_add,exp_log (by unfold normalizer;positivity),exp_half,exp_log (by positivity),
    normalizer, ← sqrt_mul (by positivity)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [one_div,div_inv_eq_mul]
  have hh : π * (2*(8*v+7/12)) * exp 1 ≤ 4 * (2*(8*v+7/12)) * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity)) exp_one_lt_three.le
      (exp_pos _).le (by positivity)
  exact hh.trans (by nlinarith [sqrt_nonneg v,sq_sqrt hv])

theorem large_entropy {Z : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hm : Measurable Z)
    (hi : Integrable (fun ω => Z ω^2) μ)
    (hsq : ∫ ω, Z ω^2 ∂μ ≤ v) {S : Finset ℤ}
    (hs : ∀ᵐ ω ∂μ, digit (Z ω) ∈ S) :
    ent μ (digit ∘ Z) ≤ log (20*(1+√v)) := by
  let Y := digit ∘ Z
  have hy : Measurable Y :=
    Int.measurable_floor.comp (show Measurable (fun ω => 2*Z ω+1/2) by fun_prop)
  have hp : ∀ᵐ ω ∂μ, Y ω ∈ S := hs
  have h1 := (avg_atoms hy hp (fun _ => 1)).2
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h1
  obtain ⟨hint,heq⟩ := avg_atoms hy hp (fun j : ℤ => (j:ℝ)^2)
  have h2 := integral_mono_ae hint ((hi.const_mul 8).add (integrable_const (1/2:ℝ)))
    (ae_of_all _ (fun ω => digit_sq (Z ω)))
  simp only [Pi.add_apply] at h2
  rw [integral_add (hi.const_mul 8) (integrable_const _), integral_const_mul,integral_const,
    probReal_univ,one_smul,heq] at h2
  let b := 1/(2*(8*v+7/12))
  have hb : 0 < b := by unfold b; positivity
  rw [ent_sum hp]
  apply (gaussian_entropy hb S (atom μ Y) (fun _ => measureReal_nonneg) h1.symm).trans
  apply le_trans _ (gaussian_constant hv)
  apply add_le_add le_rfl
  change 1/(2*(8*v+7/12)) * _ ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end Manuscript.D23
