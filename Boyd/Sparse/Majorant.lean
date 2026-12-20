module

public import Boyd.Sparse.LogIntegrability

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

/- Draft 23, lines 122–130, the real even truncated majorant. -/
def joint (P Q : Laurent (Index s)) (x : Torus s) :=
  max ‖torusEval P x‖ ‖torusEval Q x‖

def height (P Q : Laurent (Index s)) :=
  ∫ x, log (joint P Q x)

def truncLog (P Q : Laurent (Index s)) (n : ℕ) (x : Torus s) :=
  log (max (exp (-(n:ℝ))) (joint P Q x))

theorem joint_cont (P Q : Laurent (Index s)) : Continuous (joint P Q) :=
  (torusEval P).continuous.norm.max (torusEval Q).continuous.norm

theorem joint_even (P Q : Laurent (Index s)) (x : Torus s) :
    joint P Q (-x) = joint P Q x := by
  unfold joint
  rw [eval_herm P,eval_herm Q,Complex.norm_conj,Complex.norm_conj]

theorem trunc_cont (P Q : Laurent (Index s)) (n : ℕ) :
    Continuous (truncLog P Q n) :=
  (continuous_const.max (joint_cont P Q)).log (fun _ => (lt_max_of_lt_left (exp_pos _)).ne')

theorem joint_positive {P : Laurent (Index s)} (hp : P ≠ 0) (Q : Laurent (Index s)) :
    ∀ᵐ x ∂volume, 0 < joint P Q x := by
  filter_upwards [(log_integrable hp).2] with x hx
  exact lt_max_of_lt_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

theorem joint_integrable {P : Laurent (Index s)} (hp : P ≠ 0) (Q : Laurent (Index s)) :
    Integrable (fun x => log (joint P Q x)) volume := by
  have h1 := (log_integrable hp).1
  have hi := (integrable_const (max ‖torusEval P‖ ‖torusEval Q‖) (μ:=volume (α:=Torus s))).add h1.norm
  apply hi.mono' (joint_cont P Q).measurable.log.aestronglyMeasurable
  filter_upwards [(log_integrable hp).2] with x hx
  have hpos := lt_of_le_of_ne (norm_nonneg (torusEval P x)) (Ne.symm hx)
  have h₁ : log ‖torusEval P x‖ ≤ log (joint P Q x) :=
    log_le_log hpos (le_max_left _ _)
  have h₂ : log (joint P Q x) ≤ max ‖torusEval P‖ ‖torusEval Q‖ :=
    (log_le_self (le_max_of_le_left (norm_nonneg _))).trans
      (max_le_max ((torusEval P).norm_coe_le_norm x) ((torusEval Q).norm_coe_le_norm x))
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  have h0 : 0 ≤ max ‖torusEval P‖ ‖torusEval Q‖ := by positivity
  constructor <;> linarith [neg_le_abs (log ‖torusEval P x‖),abs_nonneg (log ‖torusEval P x‖)]

theorem trunc_tends {P : Laurent (Index s)} (hp : P ≠ 0) (Q : Laurent (Index s)) :
    Tendsto (fun n => ∫ x, truncLog P Q n x) atTop (𝓝 (height P Q)) := by
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (trunc_cont P Q n).aestronglyMeasurable) (joint_integrable hp Q).norm
  · intro n
    filter_upwards [joint_positive hp Q] with x hx
    rw [truncLog,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total (exp (-(n:ℝ))) (joint P Q x) with he|he
    · rw [max_eq_right he]
    rw [max_eq_left he,log_exp,abs_neg,abs_of_nonneg (Nat.cast_nonneg n)]
    have hl := log_le_log hx he
    rw [log_exp] at hl
    linarith [neg_le_abs (log (joint P Q x))]
  · filter_upwards [joint_positive hp Q] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (-log (joint P Q x)))] with n hn
    change -log (joint P Q x) ≤ (n:ℝ) at hn
    have hl : exp (-(n:ℝ)) ≤ joint P Q x := (le_log_iff_exp_le hx).mp (by linarith)
    rw [truncLog,max_eq_right hl]

theorem majorant {P Q : Laurent (Index s)} (hp : P ≠ 0) {H : ℝ} (hh : height P Q ≤ H) :
    ∃ u : Trig s, (∀ x, conj (u x) = u x) ∧ Herm u ∧
      (∀ x, ‖torusEval P x‖ ≤ exp (u x).re) ∧ (∀ x, ‖torusEval Q x‖ ≤ exp (u x).re) ∧
      (cf u 0).re ≤ H+1 := by
  obtain ⟨n,hn⟩ := ((trunc_tends hp Q).eventually_lt_const (show height P Q < H+1 by linarith)).exists
  let u : Trig s := ⟨fun x => (truncLog P Q n x:ℂ),Complex.continuous_ofReal.comp (trunc_cont P Q n)⟩
  have hb (x : Torus s) : joint P Q x ≤ exp (u x).re := by
    change joint P Q x ≤ exp ((truncLog P Q n x:ℂ).re)
    rw [Complex.ofReal_re,truncLog,exp_log (lt_max_of_lt_left (exp_pos _))]
    exact le_max_right _ _
  refine ⟨u,fun _ => Complex.conj_ofReal _,?_,fun x => (le_max_left _ _).trans (hb x),
    fun x => (le_max_right _ _).trans (hb x),?_⟩
  · intro x
    simp only [u,ContinuousMap.coe_mk,Complex.conj_ofReal,truncLog,joint_even]
  · rw [cf_zero]
    change (∫ x, (truncLog P Q n x:ℂ)).re ≤ _
    rw [integral_complex_ofReal,Complex.ofReal_re]
    exact hn.le

end Manuscript.D23
