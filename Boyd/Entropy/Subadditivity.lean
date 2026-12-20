module

public import Boyd.Entropy.Rounding
public import Boyd.Entropy.Scales
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open ProbabilityTheory MeasureTheory Real Finset Filter
open scoped NNReal
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex 106–112. Finite entropy subadditivity.
The joint law is uniform on its image when the map is injective.
We prove the inequality by nonnegativity of relative entropy
against the product of the marginal laws. -/
variable {Ω J : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem marginal_sum (Y : Ω → ℤ) :
    ∑ j ∈ univ.image Y, atom μ Y j = 1 := by
  have hs : ∀ᵐ ω ∂μ, Y ω ∈ univ.image Y := ae_of_all _ fun ω => mem_image_of_mem _ (mem_univ _)
  have h := (avg_atoms (measurable_of_countable Y) hs (fun _ => 1)).2
  simpa using h.symm

theorem marginal_average (Y : Ω → ℤ) :
    ent μ Y = ∑ ω, μ.real {ω} * (-log (atom μ Y (Y ω))) := by
  have hs : ∀ᵐ ω ∂μ, Y ω ∈ univ.image Y := ae_of_all _ fun ω => mem_image_of_mem _ (mem_univ _)
  obtain ⟨hi,he⟩ := avg_atoms (measurable_of_countable Y) hs (fun x => -log (atom μ Y x))
  rw [integral_fintype hi] at he
  rw [ent_sum hs]
  simpa only [smul_eq_mul,negMulLog_eq_neg,mul_neg] using he.symm

variable [Fintype J] [Nonempty Ω]

theorem subadditive (Y : Ω → J → ℤ)
    (hμ : ∀ ω, μ.real {ω} = (Fintype.card Ω:ℝ)⁻¹)
    (hi : Function.Injective Y) :
    log (Fintype.card Ω) ≤ ∑ j, ent μ (fun ω => Y ω j) := by
  classical
  let p (j : J) := atom μ (fun ω => Y ω j)
  let q (u : J → ℤ) := ∏ j, p j (u j)
  let N : ℝ := Fintype.card Ω
  have hn : 0 < N := by unfold N; positivity
  have hp (ω : Ω) (j : J) : 0 < p j (Y ω j) := by
    have ha : {ω} ⊆ {x | Y x j = Y ω j} := by simp
    have hb := measureReal_mono (μ:=μ) ha
    rw [hμ] at hb
    exact (inv_pos.mpr hn).trans_le hb
  have hq : ∑ ω, q (Y ω) ≤ 1 := by
    let S (j : J) := univ.image (fun ω => Y ω j)
    have hs : univ.image Y ⊆ Fintype.piFinset S := by
      intro u hu
      obtain ⟨w,_,rfl⟩ := mem_image.mp hu
      exact Fintype.mem_piFinset.mpr (fun j => mem_image_of_mem _ (mem_univ w))
    rw [← sum_image (s:=univ) (f:=q) hi.injOn]
    apply (sum_le_sum_of_subset_of_nonneg hs (f:=q)
      (fun u _ _ => prod_nonneg (fun _ _ => measureReal_nonneg))).trans
    unfold q
    rw [← prod_univ_sum S p]
    have he (j : J) : ∑ z ∈ S j, p j z = 1 := marginal_sum _
    simp [he]
  have hkl (ω : Ω) : N⁻¹ * log N ≤
      (∑ j, μ.real {ω} * (-log (p j (Y ω j)))) + q (Y ω) - N⁻¹ := by
    have hpos : 0 < q (Y ω) := prod_pos fun j _ => hp ω j
    have h := log_le_sub_one_of_pos (mul_pos hn hpos)
    rw [log_mul hn.ne' hpos.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hn).le
    rw [mul_sub,inv_mul_cancel_left₀ hn.ne',mul_one] at h'
    unfold q at h'
    rw [log_prod (fun j _ => (hp ω j).ne')] at h'
    rw [hμ,← mul_sum,sum_neg_distrib]
    change N⁻¹ * log N ≤ N⁻¹ * _ + (∏ j, p j (Y ω j)) - N⁻¹
    linarith
  have h := sum_le_sum (s:=univ) fun ω _ => hkl ω
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ] at h
  change N * (N⁻¹ * log N) ≤ _ + _ - N*N⁻¹ at h
  rw [mul_inv_cancel₀ hn.ne',mul_inv_cancel_left₀ hn.ne',sum_comm] at h
  simp_rw [marginal_average]
  exact h.trans (by unfold p at *;linarith)

end Manuscript.D23
