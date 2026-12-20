module

public import Boyd.Sparse.OrderedGroups
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Order.PiLex
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
scoped instance circleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
scoped instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/- Sparse_Quotients.tex, lines 122–132. Normalized Haar measure on
(ℝ/ℤ)^s and lexicographic order on its character lattice. -/
abbrev Torus (s : ℕ) := UnitAddTorus (Fin s)
abbrev Index (s : ℕ) := Lex (Fin s → ℤ)
abbrev Trig (s : ℕ) := C(Torus s, ℂ)
variable {s : ℕ}

def charF (m : Index s) : Trig s := mFourier (ofLex m)
def cf (F : Trig s) (m : Index s) := mFourierCoeff F (ofLex m)

theorem char_zero (x : Torus s) : charF 0 x = 1 := by
  change mFourier (0:Fin s → ℤ) x = _
  rw [mFourier_zero]
  rfl

theorem char_add (i j : Index s) (x : Torus s) :
    charF (i+j) x = charF i x * charF j x := mFourier_add

theorem char_neg (i : Index s) (x : Torus s) :
    charF (-i) x = conj (charF i x) := mFourier_neg

theorem char_norm (i : Index s) (x : Torus s) : ‖charF i x‖ = 1 := by
  simp only [charF,mFourier,ContinuousMap.coe_mk,AddCircle.fourier_apply,
    norm_prod,Circle.norm_coe,prod_const_one]

theorem char_sub (i : Index s) (x y : Torus s) :
    charF i (x-y) = charF i x * charF (-i) y := by
  simp only [charF,ofLex_neg,mFourier,ContinuousMap.coe_mk,Pi.add_apply,Pi.neg_apply,
    AddCircle.fourier_apply,smul_add,smul_neg,neg_smul,← prod_mul_distrib, sub_eq_add_neg,
    AddCircle.toCircle_add,Circle.coe_mul]

theorem char_inv (i : Index s) (x : Torus s) :
    charF i (-x) = charF (-i) x := by
  simp only [charF,ofLex_neg,mFourier,ContinuousMap.coe_mk,Pi.neg_apply,
    AddCircle.fourier_apply,smul_neg,neg_smul]

theorem cf_def (F : Trig s) (m : Index s) :
    cf F m = ∫ t : Torus s, charF (-m) t * F t := rfl

theorem cf_char (m j : Index s) :
    cf (charF m) j = if j=m then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin s)) (ofLex j) (ofLex m)
  unfold mFourierLp at h
  rw [ContinuousMap.inner_toLp] at h
  rw [cf_def]
  simp only [char_neg,mul_comm (conj _)]
  simpa only [Equiv.apply_eq_iff_eq, charF] using h

theorem cf_zero (F : Trig s) : cf F 0 = ∫ t, F t := by
  simp only [cf_def,neg_zero,char_zero,one_mul]

theorem integrable_trig (F : Trig s) : Integrable F volume :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cf_add (F G : Trig s) (m : Index s) : cf (F+G) m = cf F m + cf G m := by
  simp only [cf_def,add_apply,mul_add]
  exact integral_add (integrable_trig (charF (-m)*F)) (integrable_trig (charF (-m)*G))

theorem cf_const_mul (a : ℂ) (F : Trig s) (m : Index s) : cf (a • F) m = a * cf F m := by
  rw [cf_def,cf_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_apply,smul_eq_mul]
  ring

theorem cf_mul_char (j m : Index s) (F : Trig s) :
    cf (charF j*F) m = cf F (m-j) := by
  rw [cf_def,cf_def,neg_sub,sub_eq_neg_add]
  simp only [mul_apply,← mul_assoc,← char_add]

theorem parseval (F : Trig s) :
    HasSum (fun m => ‖cf F m‖^2) (∫ t, ‖F t‖^2) := by
  have h := hasSum_sq_mFourierCoeff (F.toLp 2 volume ℂ)
  have he : (∫ t, ‖F.toLp 2 volume ℂ t‖^2) = ∫ t, ‖F t‖^2 := by
    apply integral_congr_ae
    filter_upwards [F.coeFn_toLp (p:=2) volume (𝕜:=ℂ)] with x hx
    rw [hx]
  simp_rw [he,mFourierCoeff_toLp] at h
  exact ofLex.hasSum_iff.mpr h

end Manuscript.D23
