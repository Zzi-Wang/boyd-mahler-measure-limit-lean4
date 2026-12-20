module

public import Boyd.Sparse.WeakConvergence

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

def torusEval (P : Laurent (Index s)) : Trig s :=
  ∑ n ∈ P.coeff.support, (P.coeff n:ℂ) • charF n

theorem eval_herm (P : Laurent (Index s)) : Herm (torusEval P) := by
  intro x
  simp only [torusEval,_root_.sum_apply,smul_apply,smul_eq_mul,map_sum,map_mul,map_intCast]
  apply sum_congr rfl
  intro n _
  rw [char_inv,char_neg]

theorem coeff_prod (P : Laurent (Index s)) (F : Trig s) (m : Index s) :
    (cf (torusEval P * F) m).re = act P (fun j => (cf F j).re) m := by
  rw [torusEval,sum_mul,cf_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,cf_smul,cf_mul_char,← Complex.ofReal_intCast,Complex.re_ofReal_mul]

theorem coeff_prod_bound (P : Laurent (Index s)) (F : Trig s)
    (C : ℝ) (hc : ∀ x, ‖torusEval P x‖*‖F x‖ ≤ C) (S : Finset (Index s)) :
    ∑ m ∈ S, (act P (fun j => (cf F j).re) m)^2 ≤ C^2 := by
  let G := torusEval P * F
  have h := parseval G
  have hi : (∫ x, ‖G x‖^2) ≤ C^2 := by
    have hm : (fun x => ‖G x‖^2) ≤ fun _ => C^2 := by
      intro x
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [show G x = torusEval P x * F x from rfl,norm_mul]
      exact hc _
    exact (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
      (integrable_const _) (ae_of_all _ hm)).trans (by simp)
  apply le_trans _ hi
  rw [← h.tsum_eq]
  apply le_trans _ (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro m _
  rw [← coeff_prod,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

/-- Weak lower semicontinuity in Fourier coordinates. -/
theorem weak_product_bound (P : Laurent (Index s)) (u : ℕ → Trig s)
    (h : Index s → ℝ) (hw : ∀ m, Tendsto (fun n => (cf (u n) m).re) atTop (𝓝 (h m)))
    (C : ℕ → ℝ) (L : ℝ) (hc : Tendsto C atTop (𝓝 L))
    (hb : ∀ n x, ‖torusEval P x‖*‖u n x‖ ≤ C n) :
    Summable (fun m => (act P h m)^2) ∧ (∑' m, (act P h m)^2) ≤ L^2 := by
  have hv (m : Index s) :
      Tendsto (fun n => act P (fun j => (cf (u n) j).re) m) atTop (𝓝 (act P h m)) := by
    unfold act conv Finsupp.sum
    apply tendsto_finsetSum
    intro i _
    exact (hw _).const_mul _
  have ht (S : Finset (Index s)) : ∑ m ∈ S, (act P h m)^2 ≤ L^2 :=
    le_of_tendsto_of_tendsto
      (tendsto_finsetSum S (fun m _ => (hv m).pow 2))
      (hc.pow 2) (Eventually.of_forall (fun n => coeff_prod_bound P (u n) _ (hb n) S))
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) ht,tsum_le_of_sum_le' (sq_nonneg L) ht⟩

end Manuscript.D23
