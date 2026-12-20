module

public import Boyd.Sparse.QuotientTheorem
public import Boyd.Specialization.LaurentFactorization

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

def logMeasure (P : Laurent (Index s)) := ∫ x, log ‖torusEval P x‖

theorem log_nonnegative {P : Laurent (Index s)} (hp : P ≠ 0) : 0 ≤ logMeasure P := by
  obtain ⟨w,m,hw,hf⟩ := nonzero_fibers hp
  let g (x : Torus s) := log ‖torusEval P x‖
  let f (x : Torus s) (t : ℝ) := g (x+ray w t)
  have h : Integrable (Function.uncurry f) (volume.prod interval) := by
    have hm : Measurable g := (torusEval P).continuous.norm.measurable.log
    have hfm : Measurable (Function.uncurry f) :=
      hm.comp (measurable_fst.add ((ray_cont w).measurable.comp measurable_snd))
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    constructor
    · filter_upwards with t
      exact ((measurePreserving_add_right volume (ray w t)).integrable_comp
        hm.aestronglyMeasurable).mpr (log_integrable hp).1
    · change Integrable (fun t => ∫ x, ‖g (x+ray w t)‖) interval
      simp_rw [integral_add_right_eq_self (fun x => ‖g x‖)]
      exact integrable_const _
  have hn (x : Torus s) : 0 ≤ ∫ t, f x t ∂interval := by
    have hm := (hf x).trans (Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (fiber P w m x))
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul] at hm
    have h0 := Real.log_nonneg hm
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,Polynomial.logMahlerMeasure_def,
      circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le (by positivity)] at h0
    unfold f g
    simp_rw [fiber_value P w m hw]
    exact nonneg_of_mul_nonneg_right h0 (by positivity)
  have hh := integral_nonneg (μ := volume) (f := fun x => ∫ t, f x t ∂interval) hn
  rw [integral_integral_swap h] at hh
  have hconst (t : ℝ) : ∫ x, f x t = logMeasure P := integral_add_right_eq_self g _
  simp_rw [hconst,integral_const,smul_eq_mul] at hh
  have hpos : 0 < interval.real Set.univ := by
    simp [interval,volume_real_Ioc,pi_pos]
  exact nonneg_of_mul_nonneg_right hh hpos

def evalHom (x : Torus s) : Laurent (Index s) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Index s)
    { toFun := fun n => charF n.toAdd x
      map_one' := char_zero _
      map_mul' := fun i j => char_add i.toAdd j.toAdd x }

theorem evalHom_apply (x : Torus s) (P : Laurent (Index s)) :
    evalHom x P = torusEval P x := by
  rw [evalHom,AddMonoidAlgebra.lift_apply,torusEval,_root_.sum_apply]
  apply sum_congr rfl
  intro i _
  change P.coeff i • charF i x = _
  rw [smul_apply,smul_eq_mul,zsmul_eq_mul]

theorem eval_mul (P Q : Laurent (Index s)) (x : Torus s) :
    torusEval (P*Q) x = torusEval P x * torusEval Q x := by
  rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply,map_mul]

theorem height_common {P Q D : Laurent (Index s)} (hp : P ≠ 0) (hd : D ≠ 0) :
    height (P*D) (Q*D) = height P Q + logMeasure D := by
  have h := log_integrable hd
  rw [height,height,logMeasure,← integral_add (joint_integrable hp Q) h.1]
  apply integral_congr_ae
  filter_upwards [h.2,joint_positive hp Q] with x hx hpos
  rw [joint,eval_mul,eval_mul,norm_mul,norm_mul,← max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact log_mul hpos.ne' hx

theorem value_length (P : Laurent (Index s)) (x : Torus s) :
    ‖torusEval P x‖ ≤ length P.coeff := by
  rw [torusEval,_root_.sum_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  simp only [smul_apply,smul_eq_mul,norm_mul,char_norm,mul_one,Complex.norm_intCast]
  norm_cast

theorem length_bound {A B : Laurent (Index s)} (ha : A ≠ 0) {C : ℝ}
    (hc : length A.coeff + length B.coeff ≤ C) : height A B ≤ log C := by
  have h (P : Laurent (Index s)) : 0 ≤ length P.coeff := sum_nonneg fun _ _ => abs_nonneg _
  have hh : ∀ᵐ x ∂volume, log (joint A B x) ≤ log C := by
    filter_upwards [joint_positive ha B] with x hx
    apply log_le_log hx
    exact max_le ((value_length A x).trans ((le_add_of_nonneg_right (h B)).trans hc))
      ((value_length B x).trans ((le_add_of_nonneg_left (h A)).trans hc))
  simpa [height] using integral_mono_ae (joint_integrable ha B) (integrable_const (log C)) hh

theorem converse {A B P Q : Laurent (Index s)} (ha : A ≠ 0) (hp : P ≠ 0)
    (_hq : Q ≠ 0) (hcop : IsRelPrime P Q) (he : P*B = Q*A) {C : ℝ}
    (hc : length A.coeff + length B.coeff ≤ C) : height P Q ≤ log C := by
  let eqv : (Fin s → ℤ) ≃+ Index s := ⟨toLex,fun _ _ => rfl⟩
  let _ : UniqueFactorizationMonoid (Laurent (Index s)) :=
    (AddMonoidAlgebra.domCongr ℤ ℤ eqv).toMulEquiv.uniqueFactorizationMonoid
      (FirstLimit.Sparse.laurent_ufd _)
  have hdiv := hcop.dvd_of_dvd_mul_left (show P ∣ Q*A by rw [←he];exact dvd_mul_right _ _)
  obtain ⟨D,hD⟩ := hdiv
  have hd : D ≠ 0 := by intro hz; rw [hD,hz,mul_zero] at ha; contradiction
  have hh : B = Q*D := by apply mul_left_cancel₀ hp; rw [he,hD]; ring
  have hl := length_bound ha hc
  rw [hD,hh,height_common hp hd] at hl
  exact (le_add_of_nonneg_right (log_nonnegative hd)).trans hl

end Manuscript.D23
