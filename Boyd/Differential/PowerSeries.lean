module

public import Boyd.Relations.Resultants
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Tactic

@[expose] public section

/-!
# Ultrapowers and derivations on fraction fields

We take coefficientwise ultralimits of complex formal power series and
extend derivations to fraction fields. The constants of the differential
field of formal Laurent series are precisely the coefficient field.
-/

noncomputable section

namespace Manuscript.D26

open Polynomial MvPolynomial PowerSeries Filter Finset BigOperators
open scoped Matrix IntermediateField

section HyperComplexField

/-- Ultraproduct of `ℂ` over `Filter.hyperfilter ℕ`. -/
abbrev HyperComplex : Type := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℂ

/-- Canonical embedding `ℂ →+* HyperComplex`. -/
def ofComplex : ℂ →+* HyperComplex where
  toFun := Filter.Germ.const
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ofComplex_injective : Function.Injective ofComplex := fun _ _ h =>
  Filter.Germ.const_inj.mp h

instance : CharZero HyperComplex :=
  ⟨fun a b h => Nat.cast_injective (R := ℂ) (ofComplex_injective (by
    simpa only [map_natCast] using h))⟩

/-- Coerce a sequence `ℕ → ℂ` into `HyperComplex`. -/
def seqToHyperComplex (f : ℕ → ℂ) : HyperComplex := (↑f : HyperComplex)

/-- Ring homomorphism `(ℕ → ℂ) →+* HyperComplex` for ultraproduct evaluation. -/
def seqToHyperComplexHom : (ℕ → ℂ) →+* HyperComplex where
  toFun := seqToHyperComplex
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma seqToHyperComplex_add (f g : ℕ → ℂ) :
    seqToHyperComplex (fun k => f k + g k) = seqToHyperComplex f + seqToHyperComplex g := rfl

lemma seqToHyperComplex_mul (f g : ℕ → ℂ) :
    seqToHyperComplex (fun k => f k * g k) = seqToHyperComplex f * seqToHyperComplex g := rfl

lemma seqToHyperComplex_eq_zero_iff (f : ℕ → ℂ) :
    seqToHyperComplex f = 0 ↔ ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), f k = 0 :=
  Filter.Germ.coe_eq (l := (Filter.hyperfilter ℕ : Filter ℕ)) (f := f) (g := fun _ => (0 : ℂ))

lemma seqToHyperComplex_ne_zero_of_forall {f : ℕ → ℂ} (h : ∀ k, f k ≠ 0) :
    seqToHyperComplex f ≠ 0 := by
  intro hz
  rw [seqToHyperComplex_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz.exists
  exact h k hk

lemma seqToHyperComplex_int (z : ℤ) :
    seqToHyperComplex (fun _ => (z : ℂ)) = (z : HyperComplex) :=
  (map_intCast seqToHyperComplexHom z).symm

/-- Coefficient-wise ultraproduct of a sequence of formal power series over `ℂ`. -/
def seqToPowerSeriesHyper (f : ℕ → PowerSeries ℂ) : PowerSeries HyperComplex :=
  PowerSeries.mk fun n => seqToHyperComplex (fun k => PowerSeries.coeff n (f k))

@[simp]
lemma coeff_seqToPowerSeriesHyper (f : ℕ → PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (seqToPowerSeriesHyper f) =
      seqToHyperComplex (fun k => PowerSeries.coeff n (f k)) :=
  PowerSeries.coeff_mk n _

lemma seqToPowerSeriesHyper_add (f g : ℕ → PowerSeries ℂ) :
    seqToPowerSeriesHyper (fun k => f k + g k) =
      seqToPowerSeriesHyper f + seqToPowerSeriesHyper g := by
  ext n
  simp [map_add, seqToHyperComplex_add]

lemma seqToPowerSeriesHyper_smul (c : ℕ → ℂ) (f : ℕ → PowerSeries ℂ) :
    seqToPowerSeriesHyper (fun k => PowerSeries.C (c k) * f k) =
      PowerSeries.C (seqToHyperComplex c) * seqToPowerSeriesHyper f := by
  ext n
  simp only [coeff_seqToPowerSeriesHyper, PowerSeries.coeff_C_mul]
  rfl

lemma seqToPowerSeriesHyper_mul (f g : ℕ → PowerSeries ℂ) :
    seqToPowerSeriesHyper (fun k => f k * g k) =
      seqToPowerSeriesHyper f * seqToPowerSeriesHyper g := by
  ext n
  simp only [coeff_seqToPowerSeriesHyper, PowerSeries.coeff_mul]
  have hfn : (fun k => ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (f k) * PowerSeries.coeff p.2 (g k)) =
      ∑ p ∈ Finset.antidiagonal n,
        fun k => PowerSeries.coeff p.1 (f k) * PowerSeries.coeff p.2 (g k) := by
    funext k; simp only [Finset.sum_apply]
  change seqToHyperComplexHom (fun k => ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (f k) * PowerSeries.coeff p.2 (g k)) = _
  rw [hfn, map_sum]
  rfl

lemma seqToPowerSeriesHyper_derivative (f : ℕ → PowerSeries ℂ) :
    PowerSeries.derivative (seqToPowerSeriesHyper f) =
      seqToPowerSeriesHyper (fun k => PowerSeries.derivative (f k)) := by
  ext n
  simp only [PowerSeries.coeff_derivative, coeff_seqToPowerSeriesHyper]
  have hcast : ((n : HyperComplex) + 1) = seqToHyperComplexHom (fun _ => ((n : ℂ) + 1)) := by
    change ((n : HyperComplex) + 1) = ofComplex ((n : ℂ) + 1)
    rw [map_add, map_natCast, map_one]
  rw [hcast]
  change seqToHyperComplexHom (fun k => PowerSeries.coeff (n + 1) (f k)) *
      seqToHyperComplexHom (fun _ => ((n : ℂ) + 1)) =
    seqToHyperComplexHom (fun k => PowerSeries.coeff (n + 1) (f k) * ((n : ℂ) + 1))
  rw [← map_mul]
  rfl

lemma seqToPowerSeriesHyper_const (c : ℕ → ℂ) :
    seqToPowerSeriesHyper (fun k => PowerSeries.C (c k)) =
      PowerSeries.C (seqToHyperComplex c) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp; rfl

lemma seqToPowerSeriesHyper_one :
    seqToPowerSeriesHyper (fun _ => (1 : PowerSeries ℂ)) = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_seqToPowerSeriesHyper]; rfl
  | succ n => simp [coeff_seqToPowerSeriesHyper]; rfl

lemma seqToPowerSeriesHyper_pow (f : ℕ → PowerSeries ℂ) (d : ℕ) :
    seqToPowerSeriesHyper (fun k => f k ^ d) = seqToPowerSeriesHyper f ^ d := by
  induction d with
  | zero => simpa only [pow_zero] using seqToPowerSeriesHyper_one
  | succ d ih => simp only [pow_succ, seqToPowerSeriesHyper_mul, ih]

end HyperComplexField

section DerivationExtension

/-- Extend a derivation `D : Derivation R A A` on a domain `A` to `FractionRing A`. -/
def quotientDeriv {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (D : Derivation R A A) : Derivation R (FractionRing A) (FractionRing A) :=
  let i : A →+* FractionRing A := algebraMap A (FractionRing A)
  let fn : FractionRing A → FractionRing A := fun x =>
    let pair := IsFractionRing.div_surjective A x
    let a := pair.choose
    let b := pair.choose_spec.choose
    (i b * i (D a) - i a * i (D b)) / (i b * i b)
  have hfn_spec : ∀ x (a b : A) (_hb : b ≠ 0), i a / i b = x →
      fn x = (i b * i (D a) - i a * i (D b)) / (i b * i b) := by
    intro x a b hb hx
    dsimp only [fn]
    let pair := IsFractionRing.div_surjective A x
    let a₀ := pair.choose
    let b₀ := pair.choose_spec.choose
    have hb₀ : (b₀ : A) ≠ 0 := nonZeroDivisors.ne_zero pair.choose_spec.choose_spec.1
    have hx₀ : i a₀ / i b₀ = x := pair.choose_spec.choose_spec.2
    have hib : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb
    have hib₀ : i b₀ ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb₀
    have heq_A : a₀ * b = a * b₀ := by
      apply IsFractionRing.injective A (FractionRing A)
      rw [map_mul, map_mul]
      have hdiv : i a₀ / i b₀ = i a / i b := hx₀.trans hx.symm
      field_simp [hib, hib₀] at hdiv
      linear_combination hdiv
    have hD_A := congrArg D heq_A
    rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hD_A
    have hD_K := congrArg i hD_A
    simp only [map_add, map_mul] at hD_K
    have hib2 : i b * i b ≠ 0 := mul_ne_zero hib hib
    have hib₀2 : i b₀ * i b₀ ≠ 0 := mul_ne_zero hib₀ hib₀
    rw [div_eq_div_iff hib₀2 hib2]
    have heq_K : i a₀ * i b = i a * i b₀ := by simpa [map_mul] using congrArg i heq_A
    linear_combination (i b * i b₀) * hD_K - (i (D b) * i b₀ + i (D b₀) * i b) * heq_K
  { toFun := fn
    map_add' := fun x y => by
      rcases IsFractionRing.div_surjective A x with ⟨a₁, b₁, hb₁m, hx⟩
      rcases IsFractionRing.div_surjective A y with ⟨a₂, b₂, hb₂m, hy⟩
      have hb₁ : (b₁ : A) ≠ 0 := nonZeroDivisors.ne_zero hb₁m
      have hb₂ : (b₂ : A) ≠ 0 := nonZeroDivisors.ne_zero hb₂m
      have hib₁ : i b₁ ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb₁
      have hib₂ : i b₂ ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb₂
      have hb₁₂ : (b₁ : A) * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
      have hsum : i (a₁ * b₂ + a₂ * b₁) / i (b₁ * b₂) = x + y := by
        rw [← hx, ← hy, div_add_div _ _ hib₁ hib₂, map_add, map_mul, map_mul, map_mul,
          mul_comm (i b₁) (i a₂)]
      rw [hfn_spec (x + y) _ _ hb₁₂ hsum, hfn_spec x _ _ hb₁ hx, hfn_spec y _ _ hb₂ hy]
      simp only [D.leibniz, map_add, map_mul, smul_eq_mul]
      field_simp [hib₁, hib₂]
      ring
    map_smul' := fun r x => by
      rcases IsFractionRing.div_surjective A x with ⟨a, b, hbm, hx⟩
      have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero hbm
      have hib : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb
      have hrx : i (r • a) / i b = r • x := by
        rw [← hx, Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R A,
          map_mul, mul_div_assoc]
        rfl
      have hi_smul : ∀ z : A, i (r • z) = algebraMap R (FractionRing A) r * i z := fun z => by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A (FractionRing A), map_mul]
      rw [hfn_spec (r • x) _ _ hb hrx, hfn_spec x _ _ hb hx, D.map_smul, hi_smul a, hi_smul (D a)]
      rw [RingHom.id_apply, Algebra.smul_def]
      field_simp [hib]
    map_one_eq_zero' := by
      have h1 : i 1 / i 1 = (1 : FractionRing A) := by simp
      change fn 1 = 0
      rw [hfn_spec 1 1 1 one_ne_zero h1, D.map_one_eq_zero]
      simp
    leibniz' := fun x y => by
      rcases IsFractionRing.div_surjective A x with ⟨a₁, b₁, hb₁m, hx⟩
      rcases IsFractionRing.div_surjective A y with ⟨a₂, b₂, hb₂m, hy⟩
      have hb₁ : (b₁ : A) ≠ 0 := nonZeroDivisors.ne_zero hb₁m
      have hb₂ : (b₂ : A) ≠ 0 := nonZeroDivisors.ne_zero hb₂m
      have hib₁ : i b₁ ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb₁
      have hib₂ : i b₂ ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb₂
      have hb₁₂ : (b₁ : A) * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
      have hprod : i (a₁ * a₂) / i (b₁ * b₂) = x * y := by
        rw [← hx, ← hy, div_mul_div_comm, map_mul, map_mul]
      change fn (x * y) = x • fn y + y • fn x
      rw [hfn_spec (x * y) _ _ hb₁₂ hprod, hfn_spec x _ _ hb₁ hx,
        hfn_spec y _ _ hb₂ hy]
      change i a₁ / i b₁ = x at hx
      change i a₂ / i b₂ = y at hy
      simp only [D.leibniz, map_add, map_mul, smul_eq_mul, ← hx, ← hy]
      field_simp [hib₁, hib₂]
      ring }

lemma quotientDeriv_algebraMap {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (D : Derivation R A A) (a : A) :
    quotientDeriv D (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) := by
  let i : A →+* FractionRing A := algebraMap A (FractionRing A)
  let pair := IsFractionRing.div_surjective A (i a)
  let a₀ := pair.choose
  let b₀ := pair.choose_spec.choose
  have hb₀ : b₀ ≠ 0 := nonZeroDivisors.ne_zero pair.choose_spec.choose_spec.1
  have hib₀ : i b₀ ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr hb₀
  have hdiv : i a₀ / i b₀ = i a := pair.choose_spec.choose_spec.2
  have heq_A : a₀ = a * b₀ := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul]
    field_simp [hib₀] at hdiv
    linear_combination hdiv
  have hD := congrArg (fun t => i (D t)) heq_A
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at hD
  change (i b₀ * i (D a₀) - i a₀ * i (D b₀)) / (i b₀ * i b₀) = i (D a)
  rw [div_eq_iff (mul_ne_zero hib₀ hib₀)]
  have heq_K : i a₀ = i a * i b₀ := by rw [← map_mul, heq_A]
  linear_combination (i b₀) * hD - i (D b₀) * heq_K

/-- Formal derivative derivation on `FractionRing (PowerSeries C)`. -/
def psFracDeriv (C : Type*) [Field C] :
    Derivation C (FractionRing (PowerSeries C)) (FractionRing (PowerSeries C)) :=
  quotientDeriv (PowerSeries.derivative : Derivation C (PowerSeries C) (PowerSeries C))

/-- Coordinate partial derivation on `FractionRing (MvPolynomial ι C)`. -/
def mvFracDeriv (C : Type*) [Field C] {ι : Type*} [DecidableEq ι] (i : ι) :
    Derivation C (FractionRing (MvPolynomial ι C)) (FractionRing (MvPolynomial ι C)) :=
  quotientDeriv (MvPolynomial.pderiv i : Derivation C (MvPolynomial ι C) (MvPolynomial ι C))

lemma mvFracDeriv_X {C : Type*} [Field C] {ι : Type*} [DecidableEq ι] (i j : ι) :
    mvFracDeriv C i (algebraMap (MvPolynomial ι C) _ (MvPolynomial.X j)) =
      if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji
    rw [mvFracDeriv, quotientDeriv_algebraMap, MvPolynomial.pderiv_X_self, map_one, ite_eq_left rfl]
  · rw [mvFracDeriv, quotientDeriv_algebraMap, MvPolynomial.pderiv_X_of_ne hji, map_zero,
      ite_eq_right hji]

/-- `K`-algebra equivalence `FractionRing K[X] ≃ₐ[K] RatFunc K`. -/
def ratFuncFractionEquiv (K : Type*) [Field K] : FractionRing K[X] ≃ₐ[K] RatFunc K :=
  let e : FractionRing K[X] ≃ₐ[K[X]] RatFunc K := IsLocalization.algEquiv (nonZeroDivisors K[X]) _ _
  AlgEquiv.ofCommutes e.toRingEquiv fun c => by
    change e (algebraMap K[X] (FractionRing K[X]) (Polynomial.C c)) =
      algebraMap K[X] (RatFunc K) (Polynomial.C c)
    exact e.commutes (Polynomial.C c)

/-- Rational function derivative on `RatFunc K`. -/
def ratFuncDeriv (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) :=
  let e := ratFuncFractionEquiv K
  let D := quotientDeriv (Polynomial.derivative' : Derivation K K[X] K[X])
  { toFun := fun x => e (D (e.symm x))
    map_add' := fun x y => by
      change e (D (e.symm (x + y))) = e (D (e.symm x)) + e (D (e.symm y))
      rw [map_add, D.map_add, map_add]
    map_smul' := fun c x => by
      change e (D (e.symm (c • x))) = c • e (D (e.symm x))
      rw [map_smul, D.map_smul, map_smul]
    map_one_eq_zero' := by
      change e (D (e.symm 1)) = 0
      rw [map_one, D.map_one_eq_zero, map_zero]
    leibniz' := fun x y => by
      change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
      rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul] }

lemma ratFuncDeriv_algebraMap {K : Type*} [Field K] (p : K[X]) :
    ratFuncDeriv K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) p.derivative := by
  dsimp only [ratFuncDeriv]
  change (ratFuncFractionEquiv K) (quotientDeriv (Polynomial.derivative' : Derivation K K[X] K[X])
      ((ratFuncFractionEquiv K).symm (algebraMap K[X] (RatFunc K) p))) =
    algebraMap K[X] (RatFunc K) p.derivative
  have hsym : (ratFuncFractionEquiv K).symm (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (FractionRing K[X]) p := by
    apply (ratFuncFractionEquiv K).injective
    rw [AlgEquiv.apply_symm_apply]
    exact ((IsLocalization.algEquiv (nonZeroDivisors K[X])
      (FractionRing K[X]) (RatFunc K)).commutes p).symm
  rw [hsym, quotientDeriv_algebraMap]
  exact (IsLocalization.algEquiv (nonZeroDivisors K[X])
    (FractionRing K[X]) (RatFunc K)).commutes (Polynomial.derivative p)

/-- Kernel of `psFracDeriv C` is precisely the constants `Set.range (algebraMap C _)`. -/
theorem ker_psFracDeriv {C : Type*} [Field C] [CharZero C]
    {x : FractionRing (PowerSeries C)} (hx : psFracDeriv C x = 0) :
    x ∈ Set.range (algebraMap C (FractionRing (PowerSeries C))) := by
  let D := (PowerSeries.derivative : Derivation C (PowerSeries C) (PowerSeries C))
  rcases IsFractionRing.div_surjective (PowerSeries C) x with ⟨a, b, hbm, hab⟩
  have hb0 : (b : PowerSeries C) ≠ 0 := nonZeroDivisors.ne_zero hbm
  by_cases ha0 : a = 0
  · refine ⟨0, ?_⟩
    rw [map_zero, ← hab, ha0, map_zero, zero_div]
  have hdiff0 : b * D a - a * D b = 0 := by
    have hib : algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    have hmul : x * algebraMap (PowerSeries C) _ b = algebraMap (PowerSeries C) _ a := by
      rw [← hab, div_mul_cancel₀ _ hib]
    have hD := congrArg (psFracDeriv C) hmul
    rw [(psFracDeriv C).leibniz, hx, smul_zero, add_zero, smul_eq_mul] at hD
    have hD' : algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) (a * D b) =
        algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) (b * D a) := by
      dsimp only [psFracDeriv] at hD
      rw [quotientDeriv_algebraMap, quotientDeriv_algebraMap] at hD
      rw [map_mul, map_mul]
      change x * algebraMap (PowerSeries C) _ (D b) = algebraMap (PowerSeries C) _ (D a) at hD
      rw [← hD, ← hmul]
      ring
    exact sub_eq_zero.mpr (IsFractionRing.injective (PowerSeries C) _ hD').symm
  have horder_a_ne : a.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr ha0
  have horder_b_ne : (b : PowerSeries C).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hb0
  let ka := a.order.toNat
  let kb := (b : PowerSeries C).order.toNat
  have hka : (ka : ENat) = a.order := ENat.natCast_toNat horder_a_ne
  have hkb : (kb : ENat) = (b : PowerSeries C).order := ENat.natCast_toNat horder_b_ne
  have hca_ne : PowerSeries.coeff ka a ≠ 0 := PowerSeries.coeff_order ha0
  have hcb_ne : PowerSeries.coeff kb (b : PowerSeries C) ≠ 0 := PowerSeries.coeff_order hb0
  have hlt_a : ∀ i < ka, PowerSeries.coeff i a = 0 := fun i hi =>
    PowerSeries.coeff_of_lt_order_toNat i hi
  have hlt_b : ∀ i < kb, PowerSeries.coeff i (b : PowerSeries C) = 0 := fun i hi =>
    PowerSeries.coeff_of_lt_order_toNat i hi
  have hka_eq_kb : ka = kb := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcoeff := congrArg (PowerSeries.coeff (ka + kb - 1)) hdiff0
      rw [map_sub, map_zero] at hcoeff
      have hba' : PowerSeries.coeff (ka + kb - 1) (b * D a) =
          (ka : C) * PowerSeries.coeff ka a * PowerSeries.coeff kb (b : PowerSeries C) := by
        rw [PowerSeries.coeff_mul]
        rcases eq_or_ne ka 0 with hka0 | hka0
        · refine (Finset.sum_eq_zero ?_).trans ?_
          · rintro ⟨p, q⟩ hpq
            have hpq' := Finset.mem_antidiagonal.mp hpq
            rw [hlt_b p (by omega), zero_mul]
          · simp [hka0]
        · rw [Finset.sum_eq_single (kb, ka - 1)]
          · rw [PowerSeries.coeff_derivative]
            have hka1' : ka - 1 + 1 = ka := by omega
            rw [hka1', ← Nat.cast_one (R := C), ← Nat.cast_add, hka1']
            ring
          · rintro ⟨p, q⟩ hpq hne_pq
            have hpq' := Finset.mem_antidiagonal.mp hpq
            by_cases hp : p < kb
            · rw [hlt_b p hp, zero_mul]
            · have hp_ne : p ≠ kb := fun heq => hne_pq (Prod.ext heq (by omega))
              have hq : q + 1 < ka := by omega
              rw [PowerSeries.coeff_derivative, hlt_a (q + 1) hq, zero_mul, mul_zero]
          · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
      have hab' : PowerSeries.coeff (ka + kb - 1) (a * D b) =
          (kb : C) * PowerSeries.coeff ka a * PowerSeries.coeff kb (b : PowerSeries C) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (ka, kb - 1)]
        · rw [PowerSeries.coeff_derivative]
          have hkb1' : kb - 1 + 1 = kb := by omega
          rw [hkb1', ← Nat.cast_one (R := C), ← Nat.cast_add, hkb1']
          ring
        · rintro ⟨p, q⟩ hpq hne_pq
          have hpq' := Finset.mem_antidiagonal.mp hpq
          by_cases hp : p < ka
          · rw [hlt_a p hp, zero_mul]
          · have hp_ne : p ≠ ka := fun heq => hne_pq (Prod.ext heq (by omega))
            have hq : q + 1 < kb := by omega
            rw [PowerSeries.coeff_derivative, hlt_b (q + 1) hq, zero_mul, mul_zero]
        · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
      rw [hba', hab'] at hcoeff
      have hdiffC : ((ka : C) - (kb : C)) * PowerSeries.coeff ka a *
          PowerSeries.coeff kb (b : PowerSeries C) = 0 := by linear_combination hcoeff
      have hdiff_ne : (ka : C) - (kb : C) ≠ 0 := by
        intro h0
        exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
      exact hcb_ne ((mul_eq_zero.mp hdiffC).resolve_left (mul_ne_zero hdiff_ne hca_ne))
    · have hcoeff := congrArg (PowerSeries.coeff (kb + ka - 1)) hdiff0
      rw [map_sub, map_zero] at hcoeff
      have hba' : PowerSeries.coeff (kb + ka - 1) (b * D a) =
          (ka : C) * PowerSeries.coeff ka a * PowerSeries.coeff kb (b : PowerSeries C) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (kb, ka - 1)]
        · rw [PowerSeries.coeff_derivative]
          have hka1' : ka - 1 + 1 = ka := by omega
          rw [hka1', ← Nat.cast_one (R := C), ← Nat.cast_add, hka1']
          ring
        · rintro ⟨p, q⟩ hpq hne_pq
          have hpq' := Finset.mem_antidiagonal.mp hpq
          by_cases hp : p < kb
          · rw [hlt_b p hp, zero_mul]
          · have hp_ne : p ≠ kb := fun heq => hne_pq (Prod.ext heq (by omega))
            have hq : q + 1 < ka := by omega
            rw [PowerSeries.coeff_derivative, hlt_a (q + 1) hq, zero_mul, mul_zero]
        · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
      have hab' : PowerSeries.coeff (kb + ka - 1) (a * D b) =
          (kb : C) * PowerSeries.coeff ka a * PowerSeries.coeff kb (b : PowerSeries C) := by
        rw [PowerSeries.coeff_mul]
        rcases eq_or_ne kb 0 with hkb0 | hkb0
        · refine (Finset.sum_eq_zero ?_).trans ?_
          · rintro ⟨p, q⟩ hpq
            have hpq' := Finset.mem_antidiagonal.mp hpq
            rw [hlt_a p (by omega), zero_mul]
          · simp [hkb0]
        · rw [Finset.sum_eq_single (ka, kb - 1)]
          · rw [PowerSeries.coeff_derivative]
            have hkb1' : kb - 1 + 1 = kb := by omega
            rw [hkb1', ← Nat.cast_one (R := C), ← Nat.cast_add, hkb1']
            ring
          · rintro ⟨p, q⟩ hpq hne_pq
            have hpq' := Finset.mem_antidiagonal.mp hpq
            by_cases hp : p < ka
            · rw [hlt_a p hp, zero_mul]
            · have hp_ne : p ≠ ka := fun heq => hne_pq (Prod.ext heq (by omega))
              have hq : q + 1 < kb := by omega
              rw [PowerSeries.coeff_derivative, hlt_b (q + 1) hq, zero_mul, mul_zero]
          · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
      rw [hba', hab'] at hcoeff
      have hdiffC : ((ka : C) - (kb : C)) * PowerSeries.coeff ka a *
          PowerSeries.coeff kb (b : PowerSeries C) = 0 := by linear_combination hcoeff
      have hdiff_ne : (ka : C) - (kb : C) ≠ 0 := by
        intro h0
        exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
      exact hcb_ne ((mul_eq_zero.mp hdiffC).resolve_left (mul_ne_zero hdiff_ne hca_ne))
  let u : PowerSeries C := PowerSeries.mk fun n => PowerSeries.coeff (n + kb) b
  let v : PowerSeries C := PowerSeries.mk fun n => PowerSeries.coeff (n + ka) a
  have hb_eq : (b : PowerSeries C) = PowerSeries.X ^ kb * u := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hn
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
    · exact hlt_b n (by omega)
  have ha_eq : a = PowerSeries.X ^ kb * v := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hn
    · rw [PowerSeries.coeff_mk, hka_eq_kb, Nat.sub_add_cancel hn]
    · exact hlt_a n (by omega)
  have hu_unit : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [u] using hcb_ne
  obtain ⟨uinv, huinv⟩ := isUnit_iff_exists_inv.mp hu_unit
  have huv_eq : u * D v - v * D u = 0 := by
    have hX : PowerSeries.X ^ (2 * kb) * (u * D v - v * D u) = b * D a - a * D b := by
      have h1 : D a = D (PowerSeries.X ^ kb) * v + PowerSeries.X ^ kb * D v := by
        rw [ha_eq, D.leibniz, smul_eq_mul, smul_eq_mul]; ring
      have h2 : D b = D (PowerSeries.X ^ kb) * u + PowerSeries.X ^ kb * D u := by
        rw [hb_eq, D.leibniz, smul_eq_mul, smul_eq_mul]; ring
      calc PowerSeries.X ^ (2 * kb) * (u * D v - v * D u)
          = (PowerSeries.X ^ kb * PowerSeries.X ^ kb) * (u * D v - v * D u) := by
            rw [two_mul, pow_add]
        _ = (PowerSeries.X ^ kb * u) * (D (PowerSeries.X ^ kb) * v + PowerSeries.X ^ kb * D v) -
            (PowerSeries.X ^ kb * v) * (D (PowerSeries.X ^ kb) * u + PowerSeries.X ^ kb * D u) := by ring
        _ = b * D a - a * D b := by rw [← hb_eq, ← ha_eq, ← h1, ← h2]
    rw [hdiff0] at hX
    exact (mul_eq_zero.mp hX).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  have hderiv_vu : D (v * uinv) = 0 := by
    have hu_deriv : D uinv = -uinv * uinv * D u := by
      have h := congrArg D huinv
      rw [D.leibniz, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      calc D uinv = D uinv * (u * uinv) := by rw [huinv, mul_one]
        _ = (u * D uinv + uinv * D u) * uinv - uinv * uinv * D u := by ring
        _ = 0 * uinv - uinv * uinv * D u := by rw [h]
        _ = -uinv * uinv * D u := by ring
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hu_deriv]
    have hsub0 : u * D v = v * D u := sub_eq_zero.mp huv_eq
    calc v * (-uinv * uinv * D u) + uinv * D v
        = -uinv * uinv * (v * D u) + uinv * (u * uinv) * D v := by rw [huinv]; ring
      _ = -uinv * uinv * (u * D v) + uinv * (u * uinv) * D v := by rw [← hsub0]
      _ = 0 := by ring
  have hconst : v * uinv = PowerSeries.C (PowerSeries.constantCoeff (v * uinv)) := by
    apply PowerSeries.derivative.ext
    · rw [hderiv_vu, PowerSeries.derivative_C]
    · simp
  let c : C := PowerSeries.constantCoeff (v * uinv)
  have hva : v = PowerSeries.C c * u := by
    calc v = v * (u * uinv) := by rw [huinv, mul_one]
      _ = (v * uinv) * u := by ring
      _ = PowerSeries.C c * u := by rw [← hconst]
  refine ⟨c, ?_⟩
  have hib : algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have ha_C : a = PowerSeries.C c * (b : PowerSeries C) := by
    rw [ha_eq, hb_eq, hva]; ring
  have ha_smul : a = c • (b : PowerSeries C) := by
    rw [ha_C, Algebra.smul_def]; rfl
  have hdiv_eq : algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) a /
      algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) b =
      algebraMap C (FractionRing (PowerSeries C)) c := by
    rw [div_eq_iff hib, ha_smul, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply C (PowerSeries C) (FractionRing (PowerSeries C))]
  exact hdiv_eq.symm.trans hab

end DerivationExtension

end Manuscript.D26
