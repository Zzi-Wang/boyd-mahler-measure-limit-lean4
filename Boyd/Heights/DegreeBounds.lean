module

public import Boyd.Heights.Dobrowolski

@[expose] public section

noncomputable section
namespace Manuscript.D26

/-- The arithmetic comparison for an isolated intersection. A height bound
linear in the exponent and a sublinear bound for the field degree force a
uniform bound on the exponent, by the Dobrowolski estimate. -/
theorem bounded_exponent_of_height_degree {β ε H B : ℝ}
    (hε : 0 < ε) (hβ : β * (1 + ε) < 1) (hH : 0 < H) (hB : 0 < B) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (ξ : K) (a : ℝ),
      ξ ≠ 0 → ¬ IsOfFinOrder ξ → 0 < a →
      (Module.finrank ℚ K : ℝ) ≤ B * a ^ β → a * weilHeight ξ ≤ H → a ≤ C := by
  obtain ⟨c, hc, hDob⟩ := dobrowolski_lower_bound hε
  let p := 1 + ε
  let r := 1 - β * p
  have hp : 0 < p := by dsimp only [p]; linarith
  have hr : 0 < r := sub_pos.mpr hβ
  refine ⟨(H * B ^ p / c) ^ r⁻¹, fun K _ _ ξ a hx horder ha hdeg hheight => ?_⟩
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := by
    change (0 : ℝ) < (Module.finrank ℚ K : ℝ)
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hdPow : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  have lower : c / d ^ p ≤ weilHeight ξ := by
    have h := hDob K ξ hx horder
    change c * d ^ (-p) ≤ weilHeight ξ at h
    rw [Real.rpow_neg hd.le, ← div_eq_mul_inv] at h
    exact h
  have hcomparison : c * a ≤ (H * B ^ p) * a ^ (β * p) := by
    calc
      c * a ≤ H * d ^ p := by
        apply (div_le_iff₀ hdPow).mp
        rw [mul_comm c, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left lower ha.le).trans hheight
      _ ≤ H * (B * a ^ β) ^ p := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdeg hp.le) hH.le
      _ = (H * B ^ p) * a ^ (β * p) := by
        rw [Real.mul_rpow hB.le (Real.rpow_nonneg ha.le β), Real.rpow_mul ha.le, mul_assoc]
  have haPow : 0 < a ^ (β * p) := Real.rpow_pos_of_pos ha _
  have hsmall : a ^ r ≤ H * B ^ p / c := by
    rw [show r = 1 - β * p from rfl, Real.rpow_sub ha, Real.rpow_one,
      div_le_div_iff₀ haPow hc]
    simpa only [mul_comm a c] using hcomparison
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ha.le r) hsmall (inv_nonneg.mpr hr.le)
  rwa [← Real.rpow_mul ha.le, mul_inv_cancel₀ hr.ne', Real.rpow_one] at hroot

end Manuscript.D26
