module

public import Boyd.Differential.PowerSeries

@[expose] public section

/-!
# Taylor expansion at a differential field point
-/

noncomputable section
namespace Manuscript.D26
open PowerSeries

section Taylor
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (f : K →+* ℂ)

namespace DifferentialTaylor

def expansion (a : K) : PowerSeries ℂ :=
  PowerSeries.mk fun n => f (D^[n] a) / (n.factorial : ℂ)

theorem coeff_expansion (a : K) (n : ℕ) :
    coeff n (expansion D f a) = f (D^[n] a) / (n.factorial : ℂ) := coeff_mk n _

theorem expansion_zero : expansion D f 0 = 0 := by
  ext n
  have h : D^[n] 0 = 0 := Function.iterate_fixed D.map_zero _
  simp [coeff_expansion, h]

theorem expansion_add (a b : K) :
    expansion D f (a+b) = expansion D f a + expansion D f b := by
  ext n
  have h : D^[n] (a + b) = D^[n] a + D^[n] b := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, D.map_add]
  simp only [coeff_expansion, map_add, h, add_div]

theorem derivative_expansion (a : K) :
    derivative (expansion D f a) = expansion D f (D a) := by
  ext n
  rw [coeff_derivative, coeff_expansion, coeff_expansion, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem expansion_one : expansion D f 1 = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_expansion]
  | succ n =>
    apply mul_right_cancel₀ (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, derivative_expansion, D.map_one_eq_zero,
      expansion_zero, derivative_one]

theorem expansion_mul (a b : K) :
    expansion D f (a*b) = expansion D f a * expansion D f b := by
  ext n
  induction n generalizing a b with
  | zero => simp [coeff_expansion, coeff_mul]
  | succ n ih =>
    apply mul_right_cancel₀ (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, derivative_expansion,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, expansion_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_expansion, derivative_expansion,
      map_add, map_add, ih, ih]

end DifferentialTaylor
open DifferentialTaylor

/-- Taylor expansion at a differential field point. This is a ring map
with prescribed constant term, commuting with formal differentiation. -/
def differentialTaylor : K →+* PowerSeries ℂ where
  toFun := expansion D f
  map_zero' := expansion_zero D f
  map_add' := expansion_add D f
  map_one' := expansion_one D f
  map_mul' := expansion_mul D f

theorem derivative_differentialTaylor (a : K) :
    derivative (differentialTaylor D f a) = differentialTaylor D f (D a) :=
  derivative_expansion D f _

theorem coeff_one_differentialTaylor (a : K) :
    coeff 1 (differentialTaylor D f a) = f (D a) := by
  change coeff 1 (expansion D f a) = _
  simp [coeff_expansion]

end Taylor

/-- Formal antiderivative with zero constant term. -/
def seriesPrimitive {K : Type} [Field K] (a : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | k + 1 => coeff k a / ((k : K) + 1)

theorem derivative_seriesPrimitive {K : Type} [Field K] [CharZero K] (a : PowerSeries K) :
    derivative (seriesPrimitive a) = a := by
  ext n
  rw [coeff_derivative, seriesPrimitive, coeff_mk]
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

/-- Coefficientwise passage to the ultraproduct is multiplicative. -/
def seriesLimit : (ℕ → PowerSeries ℂ) →+* PowerSeries HyperComplex where
  toFun := seqToPowerSeriesHyper
  map_zero' := by
    change seqToPowerSeriesHyper (fun _ => 0) = 0
    have h := seqToPowerSeriesHyper_const (fun _ => 0)
    simpa only [map_zero, seqToHyperComplex, show (↑(fun _ : ℕ => (0 : ℂ)) : HyperComplex) = 0
      from rfl] using h
  map_one' := seqToPowerSeriesHyper_one
  map_add' := seqToPowerSeriesHyper_add
  map_mul' := seqToPowerSeriesHyper_mul

end Manuscript.D26
