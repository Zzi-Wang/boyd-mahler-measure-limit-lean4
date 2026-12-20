module

public import Boyd.Sparse.FirstCoefficient

@[expose] public section

open PowerSeries Finset Filter Real
open scoped Polynomial PowerSeries
noncomputable section
namespace Manuscript.D23

/-- Sparse_Quotients.tex, th:cantor.  H² is expressed in Taylor coordinates.
The equality is in the ring of integer formal power series. -/
theorem cantor (F : ℤ⟦X⟧) (f g : ℂ⟦X⟧) {K : ℝ} (hf : H2 f) (hg : H2 g)
    (h0 : coeff 0 g = 1) (hfg : f = castZ F * g)
    (he : H2sq f + H2sq g ≤ K) :
    ∃ N D : ℤ[X], D ≠ 0 ∧ (D:ℤ⟦X⟧)*F = (N:ℤ⟦X⟧) ∧
      polyLen N + polyLen D ≤ C₀ K := by
  have hK : 1 ≤ K := by
    have h1 := (show Summable (fun i => ‖coeff i g‖^2) from hg).le_tsum 0 (fun i _ => sq_nonneg _)
    rw [h0,norm_one,one_pow] at h1
    exact h1.trans ((le_add_of_nonneg_left
      (show 0 ≤ H2sq f from tsum_nonneg (fun i => sq_nonneg _))).trans he)
  by_cases hF : F = 0
  · refine ⟨0,1,one_ne_zero,by simp [hF],?_⟩
    have hm : 0 < alphabet K := lt_of_lt_of_le (by norm_num) (alphabet_bound hK)
    have hu : 0 < U (idx K (alphabet K) (depth K (alphabet K))) :=
      (Nat.zero_le _).trans_lt (U_lower _)
    have hh : 1 ≤ C₀ K := by unfold C₀;dsimp; exact Nat.succ_le_of_lt (by positivity)
    have ht : 1 ≤ (C₀ K:ℝ) := by exact_mod_cast hh
    have ho : (1:ℤ[X]).support = {0} := by
      ext i
      rw [Polynomial.mem_support_iff,Polynomial.coeff_one,mem_singleton]
      split_ifs with hh <;> simp [hh]
    simp only [polyLen,Polynomial.support_zero,ho,sum_empty,zero_add,sum_singleton,AddMonoidAlgebra.coeff_one_zero,Int.cast_one,abs_one]
    exact ht
  obtain ⟨sf,hf'⟩ := real_seq hf
  obtain ⟨sg,hg'⟩ := real_seq hg
  obtain ⟨A,B,hne,hb,hrel⟩ := discrete_separation _ _ hK sf sg
    ((add_le_add hf' hg').trans he) (quotient_separation F hf hg hfg h0)
  obtain ⟨d,ha,hd⟩ := clear_pair A B
  have hw := (joint_zero F hfg ha hd h0).mp hrel
  have hD : shiftPoly A d ≠ 0 := by
    intro hz
    rw [hz,Polynomial.coe_zero,zero_mul,zero_add] at hw
    rcases hne with h|h
    · exact shift_nonzero ha h hz
    · apply shift_nonzero hd h
      apply Polynomial.coe_injective ℤ
      exact hw.trans Polynomial.coe_zero.symm
  refine ⟨-shiftPoly B d,shiftPoly A d,hD,?_,?_⟩
  · rw [Polynomial.coe_neg]
    exact eq_neg_of_add_eq_zero_left hw
  · have hn (Q : ℤ[X]) : polyLen (-Q) = polyLen Q := by
      simp [polyLen,Polynomial.support_neg]
    rw [hn,shift_len ha,shift_len hd,add_comm]
    exact hb

end Manuscript.D23
