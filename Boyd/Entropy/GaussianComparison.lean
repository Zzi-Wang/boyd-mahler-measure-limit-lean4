module

public import Boyd.Entropy.SmallVariance
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open ProbabilityTheory MeasureTheory Real Filter Finset
open scoped NNReal
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex 75. Conditional on digit j the independent uniform
noise has density one on bin j. Endpoints have zero Lebesgue measure. -/
def bin (j : ℤ) := Set.Ioc ((j:ℝ)-1/2) ((j:ℝ)+1/2)

theorem bins (S : Finset ℤ) : (S:Set ℤ).PairwiseDisjoint bin := by
  rw [Set.pairwiseDisjoint_iff]
  rintro i _ j _ ⟨x,⟨hi,hi'⟩,hj,hj'⟩
  by_contra h
  rcases lt_or_gt_of_ne h with hl|hl
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith

def normalizer (b : ℝ) := √(π/b)
def gaussian (b x : ℝ) := exp (-b*x^2)/normalizer b

theorem gaussian_mass {b : ℝ} (hb : 0 < b) (S : Finset ℤ) :
    (∑ j ∈ S, ∫ x in bin j, gaussian b x) ≤ 1 := by
  have hi : Integrable (gaussian b) volume :=
    (integrable_exp_neg_mul_sq hb).div_const _
  rw [← integral_biUnion_finset (s:=bin) S (fun j _ => measurableSet_Ioc : ∀ j ∈ S, MeasurableSet (bin j))
    (bins S) (fun _ _ => hi.integrableOn)]
  apply (setIntegral_le_integral hi (ae_of_all _ (fun x => by
    unfold gaussian normalizer; positivity))).trans
  unfold gaussian normalizer
  rw [integral_div,integral_gaussian,div_self (by positivity)]

/-- The pointwise log inequality in the Gaussian maximum entropy bound. -/
theorem gaussian_point {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (x : ℝ) :
    negMulLog p + p - p * log (normalizer b) - p*b*x^2 ≤ gaussian b x := by
  have hg : 0 < gaussian b x := by unfold gaussian normalizer;positivity
  have he := self_sub_one_le_mul_log (div_nonneg hp hg.le)
  have hh := mul_le_mul_of_nonneg_right he hg.le
  rcases hp.eq_or_lt with heq | hpos
  · simpa [← heq] using hg.le
  have hl : log (gaussian b x) = -b*x^2 - log (normalizer b) := by
    rw [gaussian,log_div (exp_pos _).ne' (by unfold normalizer;positivity),log_exp]
  rw [log_div hpos.ne' hg.ne',hl,sub_mul,div_mul_cancel₀ _ hg.ne',
      mul_right_comm (p / gaussian b x),div_mul_cancel₀ _ hg.ne'] at hh
  simp only [negMulLog_def]
  linarith

theorem bin_entropy {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (j : ℤ) :
    negMulLog p + p - p*log (normalizer b) - p*b*((j:ℝ)^2+1/12) ≤
      ∫ x in bin j, gaussian b x := by
  let d := negMulLog p + p - p*log (normalizer b)
  have h₁ : Continuous (fun x : ℝ => d - p*b*x^2) := by fun_prop
  have h₂ : Integrable (gaussian b) volume := (integrable_exp_neg_mul_sq hb).div_const _
  have he := setIntegral_mono_on (s:=bin j) (h₁.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    h₂.integrableOn measurableSet_Ioc (fun x _ => gaussian_point hb hp x)
  apply le_trans _ he
  rw [bin, ← intervalIntegral.integral_of_le (by linarith : (j:ℝ)-1/2 ≤ j+1/2)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => p*b*x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow,smul_eq_mul]
  unfold d
  norm_num
  apply le_of_eq
  ring

theorem gaussian_entropy {b : ℝ} (hb : 0 < b) (S : Finset ℤ) (p : ℤ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j ∈ S, p j = 1) :
    ∑ j ∈ S, negMulLog (p j) ≤ log (normalizer b) +
      b*((∑ j ∈ S, p j*(j:ℝ)^2)+1/12) := by
  have he := (Finset.sum_le_sum (s:=S) fun j _ => bin_entropy hb (hp j) j).trans (gaussian_mass hb S)
  simp only [mul_add, mul_right_comm (p _) b, sum_sub_distrib,sum_add_distrib,← sum_mul,ht] at he
  linarith

end Manuscript.D23
