module

public import Boyd.Sparse.TorusSlices
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate Polynomial
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

theorem nonzero_fibers {P : Laurent (Index s)} (hp : P ≠ 0) :
    ∃ (w : Fin s → ℤ) (m : ℤ), (∀ i ∈ P.coeff.support, m ≤ proj w i) ∧
      ∀ x, 1 ≤ ‖(fiber P w m x).coeff 0‖ := by
  have hs : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun he => hp (AddMonoidAlgebra.ext (by rw [he,AddMonoidAlgebra.coeff_zero])))
  obtain ⟨w,hw⟩ := direction P.coeff.support
  obtain ⟨i,hi,hmin⟩ := exists_min_image P.coeff.support (proj w) hs
  refine ⟨w,proj w i,hmin,fun x => ?_⟩
  rw [fiber,Polynomial.finsetSum_coeff,sum_eq_single_of_mem i hi,Polynomial.coeff_C_mul_X_pow,
    sub_self,Int.toNat_zero,ite_eq_left rfl,norm_mul,char_norm,mul_one]
  · rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hi)
  · intro j hj hne
    have hh := (hmin j hj).lt_of_ne fun he => hne (hw hj hi he.symm)
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega)]

def interval : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
instance finite_interval : IsFiniteMeasure interval := by unfold interval;infer_instance
instance nonzero_interval : NeZero interval := by
  unfold interval
  exact ⟨by simp [pi_pos]⟩

theorem fiber_nonzero {F : ℂ[X]} (hf : 1 ≤ ‖F.coeff 0‖) :
    ∀ᵐ t ∂interval, ‖F.eval (circleMap 0 1 t)‖ ≠ 0 := by
  have hn : F ≠ 0 := by intro h; norm_num [h] at hf
  have hc := (Polynomial.finite_setOfPred_isRoot hn).countable.preimage_circleMap 0
    (show (1:ℝ) ≠ 0 by norm_num)
  apply ae_restrict_of_ae
  filter_upwards [hc.ae_notMem volume] with t ht
  exact norm_ne_zero_iff.mpr ht

theorem fiber_estimate {F : ℂ[X]} (hf : 1 ≤ ‖F.coeff 0‖) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ θ, log ‖F.eval (circleMap 0 1 θ)‖ ≤ C) :
    Integrable (fun θ => log ‖F.eval (circleMap 0 1 θ)‖) interval ∧
      (∫ θ, ‖log ‖F.eval (circleMap 0 1 θ)‖‖ ∂interval) ≤ interval.real Set.univ * (2*C) := by
  let g := fun θ => log ‖F.eval (circleMap 0 1 θ)‖
  have hi : Integrable g interval := (Polynomial.intervalIntegrable_mahlerMeasure F).1
  have hm : 1 ≤ F.mahlerMeasure :=
    hf.trans (by simpa using Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 F)
  have hn : 0 ≤ ∫ θ, g θ ∂interval := by
    have hp := log_nonneg hm
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,Polynomial.logMahlerMeasure_def,
      circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le (by positivity)] at hp
    exact nonneg_of_mul_nonneg_right hp (by positivity)
  refine ⟨hi,?_⟩
  have hh : (fun θ => ‖g θ‖) ≤ fun θ => 2*C - g θ := by
    intro θ
    change |g θ| ≤ _
    rw [abs_le]
    change -(2*C-g θ) ≤ g θ ∧ g θ ≤ 2*C-g θ
    have hθ : g θ ≤ C := h θ
    constructor <;> linarith
  have hle := integral_mono hi.norm ((integrable_const (2*C)).sub hi) hh
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (integrable_const _) hi,integral_const,smul_eq_mul] at hle
  exact hle.trans (sub_le_self _ hn)

theorem log_integrable {P : Laurent (Index s)} (hp : P ≠ 0) :
    Integrable (fun x => log ‖torusEval P x‖) volume ∧
      (∀ᵐ x ∂volume, ‖torusEval P x‖ ≠ 0) := by
  obtain ⟨w,m,hw,hf⟩ := nonzero_fibers hp
  let g (x : Torus s) := log ‖torusEval P x‖
  let f (p : Torus s × ℝ) := g (p.1+ray w p.2)
  have hgm : Measurable g := (torusEval P).continuous.norm.measurable.log
  have hfm : Measurable f := hgm.comp (measurable_fst.add ((ray_cont w).measurable.comp measurable_snd))
  let C := ‖torusEval P‖
  have he (x : Torus s) :
      Integrable (fun t => f (x,t)) interval ∧
      (∫ t, ‖f (x,t)‖ ∂interval) ≤ interval.real Set.univ * (2*C) := by
    unfold f g
    simp_rw [fiber_value P w m hw]
    apply fiber_estimate (hf x) (norm_nonneg _)
    intro t
    rw [← fiber_value P w m hw]
    exact (log_le_self (norm_nonneg _)).trans ((torusEval P).norm_coe_le_norm _)
  have hi : Integrable f (volume.prod interval) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (he x).1,?_⟩
    apply (integrable_const (interval.real Set.univ*(2*C))).mono'
      hfm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (he x).2
  obtain ⟨t,ht⟩ := hi.prod_left_ae.exists
  constructor
  · exact ((measurePreserving_add_right volume (ray w t)).integrable_comp
      hgm.aestronglyMeasurable).mp ht
  · have ht' : ∀ᵐ t ∂interval, ∀ᵐ x ∂volume, ‖torusEval P (x+ray w t)‖ ≠ 0 := by
      apply (Measure.ae_ae_comm ?_).mp
      · filter_upwards with x
        simp_rw [fiber_value P w m hw]
        exact fiber_nonzero (hf x)
      · exact ((torusEval P).continuous.norm.comp
          (continuous_fst.add ((ray_cont w).comp continuous_snd))).measurable
          (measurableSet_singleton (0:ℝ)).compl
    obtain ⟨u,hu⟩ := ht'.exists
    have H := measurePreserving_add_right (volume : Measure (Torus s)) (ray w u)
    rw [← H.map_eq]
    exact (ae_map_iff H.measurable.aemeasurable
      ((torusEval P).continuous.norm.measurable (measurableSet_singleton (0:ℝ)).compl)).mpr hu

end Manuscript.D23
