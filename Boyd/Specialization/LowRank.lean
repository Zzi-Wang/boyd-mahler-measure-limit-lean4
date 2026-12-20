module

public import Boyd.Specialization.BoydLawton

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Finset

noncomputable section
namespace Manuscript.D26

open Manuscript.D23

def rationalWeight {s : ℕ} (ψ : Index s →+ ℤ) : (Fin s → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i * (ψ (toLex (Pi.single i 1)) : ℚ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_assoc, Finset.mul_sum]

theorem rationalWeight_toRat {s : ℕ} (ψ : Index s →+ ℤ) (x : Index s) :
    rationalWeight ψ (toRat x) = (ψ x : ℚ) := by
  have hx := congrArg ψ (index_eq_sum_single x)
  simp only [map_sum, map_zsmul] at hx
  simp only [zsmul_eq_mul] at hx
  change (∑ i, (ofLex x i : ℚ) * (ψ (toLex (Pi.single i 1)) : ℚ)) = (ψ x : ℚ)
  exact_mod_cast hx.symm

private theorem specIntegral_eq_of_proportional {s : ℕ} (P : Laurent (Index s))
    {ϕ ψ : Index s →+ ℤ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (v₀ : Index s)
    (h : ∀ v ∈ P.coeff.support, a * (ϕ v - ϕ v₀) = b * (ψ v - ψ v₀)) :
    (∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 ϕ P) t‖) =
      ∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 ψ P) t‖ := by
  let d := a * ϕ v₀ - b * ψ v₀
  have hchar (v : Index s) (hv : v ∈ P.coeff.support) (t : UnitAddCircle) :
      (AddCircle.fourier (ϕ v) (a • t) : ℂ) =
        (AddCircle.fourier d t : ℂ) * (AddCircle.fourier (ψ v) (b • t) : ℂ) := by
    have hrel : ϕ v * a = d + ψ v * b := by
      dsimp only [d]
      nlinarith only [h v hv]
    simp only [AddCircle.fourier_apply, smul_smul, hrel, add_smul, AddCircle.toCircle_add,
      Circle.coe_mul]
  have hnorm (t : UnitAddCircle) : ‖eval1 (spec1 ϕ P) (a • t)‖ =
      ‖eval1 (spec1 ψ P) (b • t)‖ := by
    have heval : eval1 (spec1 ϕ P) (a • t) =
        (AddCircle.fourier d t : ℂ) * eval1 (spec1 ψ P) (b • t) := by
      simp only [eval1_spec1, torusEval, _root_.sum_apply, smul_apply, charF_dualMap, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [hchar v hv]
      simp only [smul_eq_mul]
      ring
    rw [heval, norm_mul]
    simp [AddCircle.fourier_apply]
  have preserve {m : ℤ} (hm : m ≠ 0) (w : Index s →+ ℤ) :
      (∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 w P) (m • t)‖) =
        ∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 w P) t‖ := by
    conv_rhs => rw [← (zsmul_measurePreserving hm).map_eq]
    exact (MeasureTheory.integral_map (continuous_zsmul m).aemeasurable
      ((eval1_cont _).norm.measurable.log.aestronglyMeasurable)).symm
  rw [← preserve ha, ← preserve hb]
  simp_rw [hnorm]

/-- The Newton dimensions zero and one in Draft 26's derived-set argument.
Specializations without bounded relations eventually give exactly the same measure. -/
theorem small_rank_eventually_constant {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    (hdim : newtonDim P ≤ 1) {ψ : ℕ → (Index s →+ ℤ)}
    (havoid : ∀ v : Index s, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0) :
    ∃ L : ℝ, ∀ᶠ k in atTop,
      (∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 (ψ k) P) t‖) = L := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h : P.coeff = 0 => hP (AddMonoidAlgebra.ext h))
  by_cases hsingle : ∀ v ∈ P.coeff.support, v = v₀
  · refine ⟨∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 (ψ 0) P) t‖,
      Eventually.of_forall fun k => ?_⟩
    refine specIntegral_eq_of_proportional P (a := 1) (b := 1) one_ne_zero one_ne_zero v₀ ?_
    intro v hv
    simp [hsingle v hv]
  · push Not at hsingle
    obtain ⟨w, hw, hw₀⟩ := hsingle
    have hdif (v) (hv : v ∈ P.coeff.support) : toRat v - toRat v₀ ∈ diffSpace P :=
      Submodule.subset_span ⟨v, hv, v₀, hv₀, rfl⟩
    let D : diffSpace P := ⟨toRat w - toRat v₀, hdif w hw⟩
    have hD : D ≠ 0 := by
      intro h
      have hz : toRat w = toRat v₀ :=
        sub_eq_zero.mp (congrArg (fun d : diffSpace P => (d : Fin s → ℚ)) h)
      apply hw₀
      apply ofLex.injective
      funext i
      have hi : (ofLex w i : ℚ) = (ofLex v₀ i : ℚ) := congrFun hz i
      exact_mod_cast hi
    let _ : Nontrivial (diffSpace P) := ⟨D, 0, hD⟩
    have hrank : Module.finrank ℚ (diffSpace P) = 1 :=
      le_antisymm hdim (Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ)))
    have hspan := (finrank_eq_one_iff_of_ne_zero' D hD).mp hrank
    obtain ⟨j, hj⟩ := (havoid (w - v₀) (sub_ne_zero.mpr hw₀)).exists
    refine ⟨∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 (ψ j) P) t‖, ?_⟩
    filter_upwards [havoid (w - v₀) (sub_ne_zero.mpr hw₀)] with k hk
    rw [map_sub] at hj hk
    apply specIntegral_eq_of_proportional P hj hk v₀
    intro v hv
    obtain ⟨q, hq⟩ := hspan ⟨toRat v - toRat v₀, hdif v hv⟩
    have hweight (i : ℕ) :
        q * ((ψ i w : ℚ) - (ψ i v₀ : ℚ)) = (ψ i v : ℚ) - (ψ i v₀ : ℚ) := by
      have heq := congrArg (fun d : diffSpace P => rationalWeight (ψ i) d.val) hq
      change rationalWeight (ψ i) (q • (toRat w - toRat v₀)) =
        rationalWeight (ψ i) (toRat v - toRat v₀) at heq
      simpa only [map_smul, map_sub, rationalWeight_toRat, smul_eq_mul] using heq
    have heq : ((ψ j w : ℚ) - ψ j v₀) * (ψ k v - ψ k v₀) =
        ((ψ k w : ℚ) - ψ k v₀) * (ψ j v - ψ j v₀) := by
      rw [← hweight k, ← hweight j]
      ring
    exact_mod_cast heq

end Manuscript.D26
