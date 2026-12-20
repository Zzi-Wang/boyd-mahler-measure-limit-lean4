module

public import Boyd.Sparse.Majorant

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

/-- Draft 23, Theorem th:sparse, displayed implication eq:repr.
P/Q = A/B is written as P*B = Q*A with all four nonzero in the
integral Laurent ring. The same C(H) works for every dimension. -/
theorem sparse (H : ℝ) :
    ∃ C : ℝ, ∀ (s : ℕ) (P Q : Laurent (Index s)), P ≠ 0 → Q ≠ 0 →
      height P Q ≤ H →
      ∃ A B : Laurent (Index s), A ≠ 0 ∧ B ≠ 0 ∧ P*B = Q*A ∧
        length A.coeff + length B.coeff ≤ C := by
  refine ⟨C₀ (2*exp (2*H+2)),fun s P Q hp hq hh => ?_⟩
  obtain ⟨u,hr,hs,hP,hQ,hu⟩ := majorant hp hh
  obtain ⟨h,h0,hn,hf,hg,he⟩ := multiplier_energy u hr hs hP hQ hu
  have hk : 1 ≤ 2*exp (2*H+2) := by
    obtain ⟨i,hi⟩ := least_preserved hp h h0 hn
    have hle := hf.le_tsum i (fun _ _ => sq_nonneg _)
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hi 2
    rw [sq_abs,one_pow] at hsq
    exact ((hsq.trans hle).trans (le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _))).trans he
  exact apply_separation P Q hp hq h h0 hn hf hg hk he

end Manuscript.D23
