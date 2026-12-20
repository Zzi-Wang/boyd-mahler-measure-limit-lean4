module

public import Boyd.Sparse.Multipliers
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}
abbrev Hs (s : ℕ) := ↥(Lp ℂ 2 (volume : Measure (Torus s)))

/- Sparse_Quotients.tex 130. Weak subsequence in L² via the Riesz
representation theorem and compactness of the dual ball. -/
theorem weak_subsequence (u : ℕ → Hs s) (C : ℝ) (hc : ∀ n, ‖u n‖ ≤ C) :
    ∃ (h : Hs s) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ v : Hs s, Tendsto (fun n => inner ℂ v (u (φ n))) atTop (𝓝 (inner ℂ v h)) := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let D := InnerProductSpace.toDual ℂ (Hs s)
  let B := WeakDual.toStrongDual (𝕜:=ℂ) (E:=Hs s) ⁻¹' Metric.closedBall 0 C
  have hB : IsCompact B := WeakDual.isCompact_closedBall _ _
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let _ : TopologicalSpace.MetrizableSpace B := WeakDual.metrizable_of_isCompact ℂ (Hs s) B hB
  have hb (n : ℕ) : StrongDual.toWeakDual (D (u n)) ∈ B := by
    change D (u n) ∈ Metric.closedBall 0 C
    rw [Metric.mem_closedBall,dist_zero_right,D.norm_map]
    exact hc n
  let path (n : ℕ) : B := ⟨_,hb n⟩
  obtain ⟨x,φ,hφ,hl⟩ := CompactSpace.tendsto_subseq path
  have hw := (continuous_subtypeVal.tendsto x).comp hl
  refine ⟨D.symm (WeakDual.toStrongDual x.val),φ,hφ,fun v => ?_⟩
  have he := WeakDual.tendsto_iff_forall_eval_tendsto.mp hw v
  change Tendsto (fun n => D (u (φ n)) v) atTop (𝓝 (WeakDual.toStrongDual x.val v)) at he
  have hh := (Complex.continuous_conj.tendsto _).comp he
  rw [← D.apply_symm_apply (WeakDual.toStrongDual x.val)] at hh
  simpa only [D,Function.comp_def,InnerProductSpace.toDual_apply_apply,inner_conj_symm] using hh

theorem weak_coeff (u : ℕ → Trig s) {h : Hs s} {φ : ℕ → ℕ}
    (ht : ∀ v : Hs s, Tendsto (fun n => inner ℂ v ((u (φ n)).toLp 2 volume ℂ)) atTop
      (𝓝 (inner ℂ v h))) (i : Index s) :
    Tendsto (fun n => cf (u (φ n)) i) atTop (𝓝 (mFourierCoeff h (ofLex i))) := by
  have h' := ht (mFourierBasis (ofLex i))
  simp_rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr,mFourierCoeff_toLp] at h'
  exact h'

end Manuscript.D23
