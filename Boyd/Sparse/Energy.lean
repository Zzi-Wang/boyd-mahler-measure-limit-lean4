module

public import Boyd.Sparse.WeakProducts

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

def stage (u : Trig s) (n : ℕ) := multiplier (cube s n) u
def stageError (u : Trig s) (n : ℕ) := ‖u - meanOp (cube s n) u‖

theorem stage_bounded {u : Trig s} (hr : ∀ x, conj (u x) = u x) (n : ℕ) :
    ‖stage u n‖ ≤ exp ((cf u 0).re + ‖u‖) := by
  apply (ContinuousMap.norm_le _ (exp_pos _).le).mpr
  intro x
  rw [stage,multiplier_norm (cube_pos _ _) hr,exp_le_exp]
  have h1 := ((Complex.abs_re_le_norm _).trans ((meanOp (cube s n) u).norm_coe_le_norm x)).trans
    (mean_contraction (cube_pos _ _) u)
  linarith [abs_le.mp h1]

theorem stage_le {u : Trig s} (hr : ∀ x, conj (u x) = u x)
    {P : Laurent (Index s)} (hp : ∀ x, ‖torusEval P x‖ ≤ exp (u x).re)
    {H : ℝ} (hh : (cf u 0).re ≤ H+1) (n : ℕ) (x : Torus s) :
    ‖torusEval P x‖ * ‖stage u n x‖ ≤ exp (H+1+stageError u n) := by
  apply le_trans (mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _))
  rw [stage,multiplier_norm (cube_pos _ _) hr,← exp_add,exp_le_exp]
  have h := (Complex.re_le_norm _).trans ((u-meanOp (cube s n) u).norm_coe_le_norm x)
  rw [sub_apply, Complex.sub_re] at h
  unfold stageError
  linarith

theorem weak_multiplier {u : Trig s} (hr : ∀ x, conj (u x) = u x) (hs : Herm u) :
    ∃ (h : Index s → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ h 0 = 1 ∧ (∀ i < 0,h i = 0) ∧
      (∀ i, Tendsto (fun n => (cf (stage u (φ n)) i).re) atTop (𝓝 (h i))) ∧
      ∃ w : Hs s, (∀ i, mFourierCoeff w (ofLex i) = (h i:ℂ)) ∧
        ∀ v : Hs s, Tendsto (fun n => inner ℂ v ((stage u (φ n)).toLp 2 volume ℂ))
          atTop (𝓝 (inner ℂ v w)) := by
  let L : Trig s →L[ℂ] Hs s := ContinuousMap.toLp 2 volume ℂ
  have hb (n : ℕ) : ‖L (stage u n)‖ ≤ ‖L‖*exp ((cf u 0).re + ‖u‖) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (stage_bounded hr n) (norm_nonneg _))
  obtain ⟨w,φ,hφ,hw⟩ := weak_subsequence _ _ hb
  let h := fun i : Index s => mFourierCoeff w (ofLex i)
  have hh (i : Index s) : Tendsto (fun n => cf (stage u (φ n)) i) atTop (𝓝 (h i)) :=
    weak_coeff (stage u) (φ:=φ) hw i
  have hcf (i : Index s) (hi : i ≤ 0) : h i = if i=0 then 1 else 0 := by
    apply tendsto_nhds_unique (hh i)
    simp only [stage,multiplier_coeff _ _ i hi,tendsto_const_nhds]
  refine ⟨fun i => (h i).re,φ,hφ,by simp [hcf 0 le_rfl],?_,?_,w,?_,hw⟩
  · intro i hi
    change (h i).re = 0
    rw [hcf i hi.le,ite_eq_right hi.ne,Complex.zero_re]
  · exact fun i => (Complex.continuous_re.tendsto _).comp (hh i)
  · intro i
    have hc := (Complex.continuous_conj.tendsto _).comp (hh i)
    have he : conj (h i) = h i := by
      apply tendsto_nhds_unique hc
      simp only [Function.comp_def,stage,real_coeff (multiplier_herm hs _)]
      exact hh i
    exact (Complex.conj_eq_iff_re.mp he).symm

theorem multiplier_energy {P Q : Laurent (Index s)} (u : Trig s) (hr : ∀ x, conj (u x) = u x)
    (hs : Herm u) (hp : ∀ x, ‖torusEval P x‖ ≤ exp (u x).re)
    (hq : ∀ x, ‖torusEval Q x‖ ≤ exp (u x).re)
    {H : ℝ} (hh : (cf u 0).re ≤ H+1) :
    ∃ h : Index s → ℝ, h 0 = 1 ∧ (∀ i < 0, h i = 0) ∧
      Summable (fun i => (act P h i)^2) ∧ Summable (fun i => (act Q h i)^2) ∧
      (∑' i, (act P h i)^2)+(∑' i, (act Q h i)^2) ≤ 2*exp (2*H+2) := by
  obtain ⟨h,φ,hφ,h0,hn,hw,_⟩ := weak_multiplier hr hs
  have hδ : Tendsto (fun n => stageError u (φ n)) atTop (𝓝 0) := by
    simpa only [stageError,Function.comp_apply,sub_self,norm_zero] using
      ((fejer_tendsto u).comp hφ.tendsto_atTop).const_sub u |>.norm
  have hc := (hδ.const_add (H+1)).rexp
  rw [add_zero] at hc
  obtain ⟨hf,hf'⟩ := weak_product_bound P (fun n => stage u (φ n)) h hw _ _ hc
    (fun n => stage_le hr hp hh (φ n))
  obtain ⟨hg,hg'⟩ := weak_product_bound Q (fun n => stage u (φ n)) h hw _ _ hc
    (fun n => stage_le hr hq hh (φ n))
  refine ⟨h,h0,hn,hf,hg, (add_le_add hf' hg').trans_eq ?_⟩
  rw [← two_mul,sq,← exp_add,show H+1+(H+1)=2*H+2 by ring]

end Manuscript.D23
