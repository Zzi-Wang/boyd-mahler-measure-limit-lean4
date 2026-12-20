module

public import Boyd.Sparse.FourierCoefficients
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

/- Sparse_Quotients.tex 126, product Fejér sums, indexed by a cube.
For an arbitrary window B this is convolution with the normalized
squared modulus of its Dirichlet sum. -/
def meanOp (B : Finset (Index s)) (F : Trig s) : Trig s :=
  ((B.card:ℂ)⁻¹) • ∑ i ∈ B, ∑ j ∈ B, cf F (i-j) • charF (i-j)

def kernelF (B : Finset (Index s)) (t : Torus s) : ℝ :=
  ((B.card:ℝ)⁻¹) * ‖∑ i ∈ B, charF i t‖^2

theorem kernelF_sum (B : Finset (Index s)) (t : Torus s) :
    (kernelF B t:ℂ) = ((B.card:ℂ)⁻¹) * ∑ i ∈ B, ∑ j ∈ B, charF (i-j) t := by
  unfold kernelF
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,map_sum,Finset.sum_mul_sum]
  simp only [sub_eq_add_neg,char_add,char_neg]

theorem kernelF_cont (B : Finset (Index s)) : Continuous (kernelF B) := by
  unfold kernelF
  fun_prop

theorem kernelF_nonneg (B : Finset (Index s)) (x : Torus s) : 0 ≤ kernelF B x := by
  unfold kernelF; positivity

theorem mean_integral (B : Finset (Index s)) (F : Trig s) (x : Torus s) :
    meanOp B F x = ∫ y, (kernelF B (x-y):ℂ) * F y := by
  have hi (i j : Index s) : Integrable (fun y => charF (i-j) (x-y) * F y) volume :=
    (show Continuous (fun y => charF (i-j) (x-y) * F y) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [meanOp,smul_apply,_root_.sum_apply,smul_eq_mul,kernelF_sum,
    mul_assoc,Finset.sum_mul,integral_const_mul]
  rw [integral_finsetSum B (fun i _ => integrable_finsetSum B (fun j _ => hi i j))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum B (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  simp only [char_sub,mul_assoc,integral_const_mul,cf_def]
  rw [mul_comm]

theorem mean_char (B : Finset (Index s)) (m : Index s) :
    meanOp B (charF m) =
    ((B.card:ℂ)⁻¹ * ((B.filter (fun i => i-m ∈ B)).card:ℂ)) • charF m := by
  have h (i : Index s) :
      ∑ j ∈ B, cf (charF m) (i-j) • charF (i-j) =
        if i-m ∈ B then charF m else 0 := by
    by_cases hi : i-m ∈ B
    · rw [sum_eq_single_of_mem (i-m) hi,ite_eq_left hi,sub_sub_cancel,cf_char,ite_eq_left rfl,one_smul]
      intro j hj hne
      rw [cf_char,ite_eq_right]
      · ext x; simp
      exact fun he => hne (by rw [← he, sub_sub_cancel])
    · rw [ite_eq_right hi]
      apply sum_eq_zero
      intro j hj
      rw [cf_char,ite_eq_right]
      · ext x; simp
      exact fun he => hi (by rw [← he,sub_sub_cancel];exact hj)
  unfold meanOp
  simp_rw [h]
  rw [← sum_filter,sum_const, mul_smul]
  exact congrArg (fun x : Trig s => (B.card:ℂ)⁻¹ • x) (Nat.cast_smul_eq_nsmul ℂ _ _).symm

theorem kernelF_mass {B : Finset (Index s)} (hb : B.Nonempty) (x : Torus s) :
    (∫ y : Torus s, kernelF B (x-y)) = 1 := by
  have h := mean_integral B (charF 0) x
  have hn : (B.card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hb).ne'
  rw [mean_char] at h
  simp only [sub_zero,filter_mem_eq_inter,inter_self,inv_mul_cancel₀ hn,one_smul,char_zero,
    mul_one, integral_complex_ofReal] at h
  exact_mod_cast h.symm

theorem mean_contraction {B : Finset (Index s)} (hb : B.Nonempty) (F : Trig s) :
    ‖meanOp B F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  rw [mean_integral]
  have h := (show Continuous (fun y => kernelF B (x-y)) from (kernelF_cont B).comp
    (continuous_const.sub continuous_id')).integrable_of_hasCompactSupport (μ:=volume)
      (HasCompactSupport.of_compactSpace _)
  apply (norm_integral_le_of_norm_le (h.mul_const ‖F‖) ?_).trans
  · rw [integral_mul_const,kernelF_mass hb,one_mul]
  · filter_upwards with y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (kernelF_nonneg B _)]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm y) (kernelF_nonneg B _)

end Manuscript.D23
