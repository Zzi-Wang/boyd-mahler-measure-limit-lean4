module

public import Boyd.Entropy.Subadditivity
public import Mathlib.Data.Fin.Rev

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Manuscript.D23

/- Draft 23, lines 89–94. A point of Alphabet M represents an integer in [-M,M]. -/
abbrev Alphabet (M : ℕ) := Fin (2*M+1)
def val {M : ℕ} (x : Alphabet M) : ℤ := x.val - (M:ℤ)
def uniform (M : ℕ) : Measure (Alphabet M) := Measure.uniformOfFinset univ

instance probability (M : ℕ) : IsProbabilityMeasure (uniform M) := by
  constructor
  rw [uniform,Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,filter_true]
  exact ENNReal.div_self (by simp [Alphabet]) (by finiteness)

theorem singleton {M : ℕ} (x : Alphabet M) :
    (uniform M).real {x} = ((2:ℝ)*M+1)⁻¹ := by
  rw [Measure.real_def,uniform,Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ x),
    ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp [Alphabet]

theorem centered (M : ℕ) :
    ∫ x, (val x : ℝ) ∂(uniform M) = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [singleton,smul_eq_mul,← mul_sum]
  have h := Equiv.sum_comp Fin.revPerm (fun x : Alphabet M => (val x:ℝ))
  have he (x : Alphabet M) : (val (Fin.revPerm x):ℝ) = -(val x:ℝ) := by
    have hl : val (Fin.revPerm x) = -val x := by
      change (((2*M+1-(x.val+1):ℕ):ℤ) - M = -((x.val:ℤ)-M))
      have := x.isLt
      omega
    rw [hl,Int.cast_neg]
  simp_rw [he,sum_neg_distrib] at h
  have : ∑ x : Alphabet M, (val x:ℝ) = 0 := by linarith
  rw [this,mul_zero]

theorem val_bound {M : ℕ} (x : Alphabet M) : |(val x:ℝ)| ≤ M := by
  have h : |val x| ≤ (M:ℤ) := by
    rw [abs_le]
    have := x.isLt
    unfold val
    omega
  exact_mod_cast h

variable (ι : Type*) [Fintype ι] (M : ℕ)
def sample : Measure (ι → Alphabet M) := Measure.pi (fun _ => uniform M)

instance sampleProb : IsProbabilityMeasure (sample ι M) := by
  unfold sample; infer_instance

theorem sample_point [DecidableEq ι] (ω : ι → Alphabet M) :
    (sample ι M).real {ω} = (Fintype.card (ι → Alphabet M):ℝ)⁻¹ := by
  rw [Measure.real_def,sample,Measure.pi_singleton,ENNReal.toReal_prod]
  simp only [← Measure.real_def,singleton, Finset.prod_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat,inv_pow]

def coord (i : ι) (ω : ι → Alphabet M) : ℝ := val (ω i)

theorem coord_center (i : ι) : ∫ ω, coord ι M i ω ∂(sample ι M) = 0 := by
  have hp := measurePreserving_eval (fun _ : ι => uniform M) i
  have h := integral_map (μ:=Measure.pi (fun _ : ι => uniform M)) (f:=fun x => (val x:ℝ)) hp.measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  rw [hp.map_eq,centered] at h
  exact h.symm

theorem coord_indep : iIndepFun (coord ι M) (sample ι M) := by
  exact iIndepFun_pi (μ:=fun _ : ι => uniform M) (X:=fun _ x => (val x:ℝ))
    (fun _ => (measurable_of_countable _).aemeasurable)

def output (a : ι → ℝ) := digit ∘ linear a (coord ι M)

theorem output_bounds (a : ι → ℝ) :
    let v := varianceProxy M a
    let H := ent (sample ι M) (output ι M a)
    H ≤ log (20*(1+√v)) ∧ H ≤ 10^5 * min v (v^2) := by
  classical
  exact rounding a (coord ι M) (Nat.cast_nonneg _) (fun _ => measurable_of_countable _)
    (coord_center ι M) (fun i => ae_of_all _ fun ω => val_bound (ω i)) (coord_indep ι M)

end Manuscript.D23
