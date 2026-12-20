module

public import Boyd.Sparse.PositivePart

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

theorem cf_norm (F : Trig s) (m : Index s) : ‖cf F m‖ ≤ ‖F‖ := by
  rw [cf_def]
  have h : ∀ᵐ x ∂(volume : Measure (Torus s)), ‖charF (-m) x * F x‖ ≤ ‖F‖ := by
    filter_upwards with x
    rw [norm_mul,char_norm,one_mul]
    exact F.norm_coe_le_norm x
  simpa using norm_integral_le_of_norm_le_const h

def cfL (m : Index s) : Trig s →L[ℂ] ℂ :=
  LinearMap.mkContinuous (show Trig s →ₗ[ℂ] ℂ from
    { toFun := fun F => cf F m
      map_add' := fun x y => cf_add x y m
      map_smul' := fun a x => cf_smul x a m }) 1 (fun F => by rw [one_mul];exact cf_norm _ _)

theorem cf_one (m : Index s) : cf 1 m = if m=0 then 1 else 0 := by
  rw [← cf_char 0 m]
  have he : charF (0:Index s) = 1 := by ext x; exact char_zero x
  rw [he]

def expoArg (B : Finset (Index s)) (F : Trig s) : Trig s := (-2:ℂ) • plus B F
def multiplier (B : Finset (Index s)) (F : Trig s) : Trig s := NormedSpace.exp (expoArg B F)

theorem mul_eval (B : Finset (Index s)) (F : Trig s) (x : Torus s) :
    multiplier B F x = Complex.exp ((-2:ℂ)*plus B F x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (ContinuousMap.evalCLM ℂ x).continuous (expoArg B F)

theorem power_coeff (B : Finset (Index s)) (F : Trig s) (m : Index s)
    (hm : m ≤ 0) (n : ℕ) (hn : n ≠ 0) : cf ((expoArg B F)^n) m = 0 := by
  induction n generalizing m with
  | zero => contradiction
  | succ n ih =>
    rw [pow_succ',expoArg,smul_mul_assoc,cf_smul]
    apply mul_eq_zero_of_right
    apply plus_pos _ _ _ _ _ hm
    intro i hi
    by_cases he : n=0
    · rw [he,pow_zero,cf_one,ite_eq_right hi.ne]
    exact ih i hi.le he

theorem multiplier_coeff (B : Finset (Index s)) (F : Trig s) (m : Index s) (hm : m ≤ 0) :
    cf (multiplier B F) m = if m=0 then 1 else 0 := by
  have h := (cfL m).hasSum (NormedSpace.expSeries_hasSum_exp (𝕂:=ℂ) (expoArg B F))
  simp_rw [NormedSpace.expSeries_apply_eq, map_smul] at h
  change cfL m (NormedSpace.exp (expoArg B F)) = _
  rw [← h.tsum_eq,tsum_eq_single 0]
  · simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul]
    exact cf_one _
  intro i hi
  rw [show cfL m ((expoArg B F)^i) = 0 from power_coeff B F m hm i hi,smul_zero]

theorem multiplier_herm {F : Trig s} (hh : Herm F) (B : Finset (Index s)) :
    Herm (multiplier B F) := by
  intro x
  rw [mul_eval,mul_eval,← Complex.exp_conj,map_mul,plus_herm hh B x,map_neg,map_ofNat]

theorem multiplier_norm {B : Finset (Index s)} (hb : B.Nonempty)
    {F : Trig s} (hr : ∀ x, conj (F x) = F x) (x : Torus s) :
    ‖multiplier B F x‖ = exp ((cf F 0).re - (meanOp B F x).re) := by
  rw [mul_eval,Complex.norm_exp,split_mean hb hr]
  congr 1
  simp [Complex.mul_re]
  ring

end Manuscript.D23
