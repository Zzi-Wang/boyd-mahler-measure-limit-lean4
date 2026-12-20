module

public import Boyd.Sparse.Energy
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate Polynomial
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

/- Standard log-integrability fact invoked in Sparse_Quotients.tex 126.
Choose an integral direction separating the finitely many frequencies. -/
def proj (w : Fin s → ℤ) (n : Index s) := ∑ i, ofLex n i * w i
def coding (n : Index s) : ℤ[X] :=
  ∑ i : Fin s, Polynomial.C (ofLex n i)*Polynomial.X^i.val

theorem coding_inj : Function.Injective (coding (s:=s)) := by
  have hc (n : Index s) (j : Fin s) : (coding n).coeff j.val = ofLex n j := by
    rw [coding,Polynomial.finsetSum_coeff,sum_eq_single_of_mem j (mem_univ _),
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    intro i _ hne
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right]
    exact fun h => hne (Fin.ext h.symm)
  intro n m h
  apply ofLex.injective
  funext j
  rw [← hc,← hc,h]

theorem direction (S : Finset (Index s)) :
    ∃ w : Fin s → ℤ, Set.InjOn (proj w) (S : Set (Index s)) := by
  classical
  have h : ∀ᶠ a : ℤ in cofinite, ∀ i ∈ (S:Set (Index s)), ∀ j ∈ (S:Set (Index s)),
      Polynomial.eval a (coding i) = Polynomial.eval a (coding j) → i=j := by
    rw [eventually_all_finite S.finite_toSet]
    intro i _
    rw [eventually_all_finite S.finite_toSet]
    intro j _
    by_cases he : i=j
    · exact Eventually.of_forall fun _ _ => he
    have hn := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr (coding_inj.ne he))
    rw [eventually_cofinite]
    apply hn.subset
    intro a ha
    rw [Set.mem_ofPred,Polynomial.IsRoot.def,Polynomial.eval_sub,sub_eq_zero]
    exact of_not_not (fun hne => ha (fun h => (hne h).elim))
  obtain ⟨a,ha⟩ := h.exists
  refine ⟨fun i => a^i.val,fun i hi j hj he => ha i hi j hj ?_⟩
  simpa only [proj,coding,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C] using he

def ray (w : Fin s → ℤ) (θ : ℝ) : Torus s := fun i =>
  (((w i:ℝ)*θ/(2*π) : ℝ) : UnitAddCircle)

theorem ray_cont (w : Fin s → ℤ) : Continuous (ray w) := by
  unfold ray
  fun_prop

theorem char_ray (w : Fin s → ℤ) (θ : ℝ) (i : Index s) :
    charF i (ray w θ) = (circleMap 0 1 θ) ^ proj w i := by
  simp only [charF, mFourier,ContinuousMap.coe_mk,ray,AddCircle.fourier_coe_apply,
    circleMap_zero,Complex.ofReal_one,one_mul,← Complex.exp_intCast_mul, ← Complex.exp_sum,
    proj,Int.cast_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp

theorem char_plus (i : Index s) (x y : Torus s) :
    charF i (x+y) = charF i x * charF i y := by
  simpa [char_inv] using char_sub i x (-y)

def fiber (P : Laurent (Index s)) (w : Fin s → ℤ) (m : ℤ) (x : Torus s) : ℂ[X] :=
  ∑ i ∈ P.coeff.support, Polynomial.C ((P.coeff i:ℂ)*charF i x) *
    Polynomial.X^(proj w i - m).toNat

theorem fiber_value (P : Laurent (Index s)) (w : Fin s → ℤ) (m : ℤ)
    (hl : ∀ i ∈ P.coeff.support, m ≤ proj w i) (x : Torus s) (θ : ℝ) :
    ‖torusEval P (x+ray w θ)‖ = ‖(fiber P w m x).eval (circleMap 0 1 θ)‖ := by
  let z := circleMap 0 1 θ
  have hz : ‖z‖ = 1 := by simp [z]
  have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz];norm_num)
  have he : torusEval P (x+ray w θ) = (fiber P w m x).eval z * z^m := by
    simp only [torusEval,_root_.sum_apply,smul_apply,smul_eq_mul,fiber,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [char_plus,char_ray,mul_assoc,mul_assoc,← zpow_natCast,← zpow_add₀ hn,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hl i hi)),sub_add_cancel]
  rw [he,norm_mul,norm_zpow,hz,one_zpow,mul_one]

end Manuscript.D23
