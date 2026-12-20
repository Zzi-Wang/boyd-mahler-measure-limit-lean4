module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Draft 26, BMZ Step 3: Weil Height, Kronecker's Theorem, and Dobrowolski's Lower Bound

This file defines the logarithmic Weil height `weilHeight` on number fields using Mathlib's
infinite and finite places and product formula (`NumberField.prod_abs_eq_one`), proves its
standard properties (nonnegativity, inversion invariance, power scaling, integrality criterion,
embedding invariance for algebraic integers, Kronecker's theorem, Northcott's finiteness for small
degree), and proves Dobrowolski's polynomial-exponent lower bound:

For every `ε > 0`, there exists `c > 0` such that for every number field `K` and every nonzero
non-root-of-unity `ξ : K`,
`c * (Module.finrank ℚ K : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ`.
-/

noncomputable section

namespace Manuscript.D26

open Polynomial Finset BigOperators NumberField

section WeilHeight

/-- The absolute logarithmic Weil height of an element `x` in a number field `K`:
`h(x) = (1 / [K : ℚ]) * (∑_{w ∞} mult(w) * log⁺|x|_w + ∑_{w finite} log⁺|x|_w)`. -/
def weilHeight {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  (1 / (Module.finrank ℚ K : ℝ)) *
    ((∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x))) +
     ∑ᶠ w : FinitePlace K, Real.log (max 1 (w x)))

lemma finrank_rat_pos (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))

lemma log_max_one_nonneg (r : ℝ) : 0 ≤ Real.log (max 1 r) :=
  Real.log_nonneg (le_max_left 1 r)

lemma weilHeight_nonneg {K : Type*} [Field K] [NumberField K] (x : K) :
    0 ≤ weilHeight x := by
  unfold weilHeight
  apply mul_nonneg (one_div_nonneg.mpr (finrank_rat_pos K).le)
  apply add_nonneg
  · exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (Nat.cast_nonneg _) (log_max_one_nonneg _)
  · exact finsum_nonneg fun _ => log_max_one_nonneg _

lemma weilHeight_zero {K : Type*} [Field K] [NumberField K] :
    weilHeight (0 : K) = 0 := by
  unfold weilHeight
  simp

lemma weilHeight_one {K : Type*} [Field K] [NumberField K] :
    weilHeight (1 : K) = 0 := by
  unfold weilHeight
  simp

lemma hasFiniteSupport_log_finitePlace {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    (fun w : FinitePlace K => Real.log (w x)).support.Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
  intro w hw
  simp only [Function.mem_support, ne_eq] at hw
  simp only [Function.mem_mulSupport, ne_eq]
  intro h1
  exact hw (by rw [h1, Real.log_one])

lemma hasFiniteSupport_log_max_finitePlace {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    (fun w : FinitePlace K => Real.log (max 1 (w x))).support.Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
  intro w hw
  simp only [Function.mem_support, ne_eq] at hw
  simp only [Function.mem_mulSupport, ne_eq]
  intro h1
  exact hw (by rw [h1, max_self, Real.log_one])

/-- Logarithmic form of the product formula `NumberField.prod_abs_eq_one`. -/
theorem sum_log_places_eq_zero {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x)) +
      ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have hprod := NumberField.prod_abs_eq_one hx
  have hinf_pos : 0 < ∏ w : InfinitePlace K, w x ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (InfinitePlace.pos_iff.mpr hx) _
  have hfin_supp : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  have hfin_pos : 0 < ∏ᶠ w : FinitePlace K, w x := by
    rw [finprod_eq_prod _ hfin_supp]
    exact Finset.prod_pos fun w _ => FinitePlace.pos_iff.mpr hx
  have hlog := congrArg Real.log hprod
  rw [Real.log_one, Real.log_mul hinf_pos.ne' hfin_pos.ne'] at hlog
  have h1 : Real.log (∏ w : InfinitePlace K, w x ^ w.mult) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x) := by
    rw [Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne']
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_pow]
  have h2 : Real.log (∏ᶠ w : FinitePlace K, w x) =
      ∑ᶠ w : FinitePlace K, Real.log (w x) := by
    rw [finprod_eq_prod _ hfin_supp,
      Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne']
    symm
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    rw [Finset.mem_coe, hfin_supp.mem_toFinset]
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1
    exact hw (by rw [h1, Real.log_one])
  linarith

private lemma log_max_one_inv {r : ℝ} (hr : 0 < r) :
    Real.log (max 1 r⁻¹) = Real.log (max 1 r) - Real.log r := by
  have h : max 1 r⁻¹ = max 1 r / r := by
    rcases le_or_gt 1 r with h1 | h1
    · rw [max_eq_right h1, max_eq_left (inv_le_one_of_one_le₀ h1), div_self hr.ne']
    · rw [max_eq_left h1.le, max_eq_right (one_le_inv₀ hr |>.mpr h1.le), one_div]
  rw [h, Real.log_div (lt_of_lt_of_le zero_lt_one (le_max_left 1 r)).ne' hr.ne']

theorem weilHeight_inv {K : Type*} [Field K] [NumberField K] (x : K) :
    weilHeight x⁻¹ = weilHeight x := by
  by_cases hx : x = 0
  · simp [hx]
  unfold weilHeight
  congr 1
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x⁻¹)) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x))) -
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_inv₀, log_max_one_inv (InfinitePlace.pos_iff.mpr hx), mul_sub]
  have hfin : ∑ᶠ w : FinitePlace K, Real.log (max 1 (w x⁻¹)) =
      (∑ᶠ w : FinitePlace K, Real.log (max 1 (w x))) -
      (∑ᶠ w : FinitePlace K, Real.log (w x)) := by
    have hfun : (fun w : FinitePlace K => Real.log (max 1 (w x⁻¹))) =
        (fun w : FinitePlace K => Real.log (max 1 (w x)) - Real.log (w x)) := by
      funext w
      rw [map_inv₀, log_max_one_inv (FinitePlace.pos_iff.mpr hx)]
    rw [hfun]
    exact finsum_sub_distrib (hasFiniteSupport_log_max_finitePlace hx)
      (hasFiniteSupport_log_finitePlace hx)
  have hpf := sum_log_places_eq_zero hx
  linarith

private lemma max_one_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    max 1 (r ^ n) = (max 1 r) ^ n := by
  rcases le_or_gt 1 r with h1 | h1
  · rw [max_eq_right h1, max_eq_right (one_le_pow₀ h1)]
  · rw [max_eq_left h1.le, one_pow, max_eq_left (pow_le_one₀ hr h1.le)]

theorem weilHeight_pow {K : Type*} [Field K] [NumberField K] (x : K) (n : ℕ) :
    weilHeight (x ^ n) = (n : ℝ) * weilHeight x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weilHeight_one]
  by_cases hx : x = 0
  · simp [hx, zero_pow hn, weilHeight_zero]
  unfold weilHeight
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w (x ^ n))) =
      (n : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_pow, max_one_pow (apply_nonneg w x), Real.log_pow]
    ring
  have hfin : ∑ᶠ w : FinitePlace K, Real.log (max 1 (w (x ^ n))) =
      (n : ℝ) * ∑ᶠ w : FinitePlace K, Real.log (max 1 (w x)) := by
    have hsupp := hasFiniteSupport_log_max_finitePlace hx
    have hfun : (fun w : FinitePlace K => Real.log (max 1 (w (x ^ n)))) =
        fun w : FinitePlace K => (n : ℝ) * Real.log (max 1 (w x)) := by
      funext w
      rw [map_pow, max_one_pow (apply_nonneg w x), Real.log_pow]
    rw [hfun, finsum_eq_sum _ hsupp, Finset.mul_sum]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Finset.mem_coe, hsupp.mem_toFinset]
    simp only [Function.mem_support, ne_eq] at hw ⊢
    intro h0; exact hw (by rw [h0, mul_zero])
  rw [hinf, hfin]
  ring

theorem weilHeight_zpow {K : Type*} [Field K] [NumberField K] (x : K) (m : ℤ) :
    weilHeight (x ^ m) = (|m| : ℝ) * weilHeight x := by
  cases m with
  | ofNat n =>
    simp [weilHeight_pow]
  | negSucc n =>
    rw [zpow_negSucc, weilHeight_inv, weilHeight_pow]
    have h : (|Int.negSucc n| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
      exact_mod_cast this
    rw [h]

private lemma log_max_one_mul_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (max 1 (a * b)) ≤ Real.log (max 1 a) + Real.log (max 1 b) := by
  have ha1 : (0 : ℝ) < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb1 : (0 : ℝ) < max 1 b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← Real.log_mul ha1.ne' hb1.ne']
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) ?_
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hb ha1.le

theorem weilHeight_mul_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    weilHeight (x * y) ≤ weilHeight x + weilHeight y := by
  by_cases hx : x = 0
  · simp [hx, weilHeight_zero, weilHeight_nonneg]
  by_cases hy : y = 0
  · simp [hy, weilHeight_zero, weilHeight_nonneg]
  unfold weilHeight
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (finrank_rat_pos K).le)
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w (x * y))) ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x))) +
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w y))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [map_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (log_max_one_mul_le (apply_nonneg w x) (apply_nonneg w y))
      (Nat.cast_nonneg _)
  have hfin : ∑ᶠ w : FinitePlace K, Real.log (max 1 (w (x * y))) ≤
      (∑ᶠ w : FinitePlace K, Real.log (max 1 (w x))) +
      (∑ᶠ w : FinitePlace K, Real.log (max 1 (w y))) := by
    have hsupp_x := hasFiniteSupport_log_max_finitePlace hx
    have hsupp_y := hasFiniteSupport_log_max_finitePlace hy
    have hsupp_xy := hasFiniteSupport_log_max_finitePlace (mul_ne_zero hx hy)
    rw [← finsum_add_distrib hsupp_x hsupp_y]
    refine finsum_le_finsum hsupp_xy (hsupp_x.union hsupp_y |>.subset fun w hw => ?_) fun w => ?_
    · simp only [Function.mem_support, ne_eq, Set.mem_union] at hw ⊢
      by_contra h
      push Not at h
      exact hw (by simp [h.1, h.2])
    · rw [map_mul]
      exact log_max_one_mul_le (apply_nonneg w x) (apply_nonneg w y)
  linarith

lemma finitePlace_le_one_of_isIntegral {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) (w : FinitePlace K) : w x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have h := FinitePlace.norm_le_one K w.maximalIdeal a
  have hcoe : (algebraMap (𝓞 K) K a : K) = x := rfl
  rw [hcoe, FinitePlace.norm_embedding_eq] at h
  exact h

lemma isIntegral_of_finitePlace_le_one {K : Type*} [Field K] [NumberField K]
    {x : K} (h : ∀ w : FinitePlace K, w x ≤ 1) : IsIntegral ℤ x := by
  have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1 := by
    intro v
    have hw := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
    by_contra hgt
    push Not at hgt
    have hgt' : (1 : ℝ) < (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K x) : ℝ) := by
      have h1 : 1 < (v.asIdeal.absNorm : NNReal) := HeightOneSpectrum.one_lt_absNorm_nnreal v
      have h2 := (WithZeroMulInt.toNNReal_strictMono h1) hgt
      rw [map_one] at h2
      exact_mod_cast h2
    linarith
  obtain ⟨a, ha⟩ :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x hval
  rw [← ha]
  exact a.2

/-- If `x : K` is not an algebraic integer, some finite place satisfies `w x ≥ 2`,
giving `weilHeight x ≥ log 2 / [K : ℚ]`. -/
theorem weilHeight_ge_log_two_div_finrank_of_not_isIntegral {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : ¬ IsIntegral ℤ x) :
    Real.log 2 / (Module.finrank ℚ K : ℝ) ≤ weilHeight x := by
  have hex : ∃ w : FinitePlace K, 1 < w x := by
    by_contra h
    push Not at h
    exact hx (isIntegral_of_finitePlace_le_one h)
  obtain ⟨w₀, hw₀⟩ := hex
  have h2 : (2 : ℝ) ≤ w₀ x := by
    rw [← FinitePlace.norm_embedding_eq] at hw₀ ⊢
    exact FinitePlace.two_le_norm_of_one_lt_norm K (FinitePlace.embedding w₀.maximalIdeal x) hw₀
  have hlog2 : Real.log 2 ≤ Real.log (max 1 (w₀ x)) :=
    Real.log_le_log two_pos (h2.trans (le_max_right 1 _))
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw₀; linarith
  have hfin_ge : Real.log 2 ≤ ∑ᶠ w : FinitePlace K, Real.log (max 1 (w x)) := by
    have hsupp := hasFiniteSupport_log_max_finitePlace hx0
    rw [finsum_eq_sum _ hsupp]
    have hw₀_mem : w₀ ∈ hsupp.toFinset := by
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      exact (lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2).ne'
    exact hlog2.trans (Finset.single_le_sum (fun w _ => log_max_one_nonneg (w x)) hw₀_mem)
  have hinf_nonneg : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x)) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (log_max_one_nonneg _)
  unfold weilHeight
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr (finrank_rat_pos K).le)

/-- For an algebraic integer `x : K`, the finite-place contribution vanishes and `weilHeight x`
is the average of `log⁺ ‖φ x‖` over all complex embeddings `φ : K →+* ℂ`. -/
theorem weilHeight_eq_sum_embeddings_of_isIntegral {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) :
    weilHeight x = (1 / (Module.finrank ℚ K : ℝ)) *
      ∑ φ : K →+* ℂ, Real.log (max 1 ‖φ x‖) := by
  classical
  unfold weilHeight
  have hfin0 : ∑ᶠ w : FinitePlace K, Real.log (max 1 (w x)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro w
    rw [max_eq_left (finitePlace_le_one_of_isIntegral hx w), Real.log_one]
  rw [hfin0, add_zero]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : K →+* ℂ => InfinitePlace.mk φ)
    (fun φ => Real.log (max 1 ‖φ x‖))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hcongr : ∑ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w),
      Real.log (max 1 ‖φ x‖) =
      ∑ _φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w),
      Real.log (max 1 (w x)) := by
    refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

/-- For an algebraic integer `x : K`, the product `∏_{w ∞} max(1, w x)^{mult w}` equals
`exp([K : ℚ] * weilHeight x)`. -/
theorem prod_max_one_eq_exp_of_isIntegral {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) :
    ∏ w : InfinitePlace K, (max 1 (w x)) ^ w.mult =
      Real.exp ((Module.finrank ℚ K : ℝ) * weilHeight x) := by
  have hfin0 : ∑ᶠ w : FinitePlace K, Real.log (max 1 (w x)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro w
    rw [max_eq_left (finitePlace_le_one_of_isIntegral hx w), Real.log_one]
  have hsum : (Module.finrank ℚ K : ℝ) * weilHeight x =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w x)) := by
    unfold weilHeight
    rw [hfin0, add_zero, ← mul_assoc, mul_one_div_cancel (finrank_rat_pos K).ne', one_mul]
  rw [hsum, Real.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [mul_comm, Real.exp_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)),
    Real.rpow_natCast]

private lemma isIntegral_int_map_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {x : R} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  obtain ⟨p, hp_mon, hp_eval⟩ := hx
  refine ⟨p, hp_mon, ?_⟩
  have h1 : Polynomial.eval₂ (algebraMap ℤ S) (f x) p =
      f (Polynomial.eval₂ (algebraMap ℤ R) x p) := by
    have heq : f.comp (algebraMap ℤ R) = algebraMap ℤ S := Subsingleton.elim _ _
    rw [← heq]
    exact (Polynomial.hom_eval₂ p (algebraMap ℤ R) f x).symm
  rw [h1, hp_eval, map_zero]

private lemma isIntegral_int_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {x : R} (hx : IsIntegral ℤ (f x)) :
    IsIntegral ℤ x := by
  obtain ⟨p, hp_mon, hp_eval⟩ := hx
  refine ⟨p, hp_mon, ?_⟩
  apply hf
  rw [map_zero, ← hp_eval]
  have heq : f.comp (algebraMap ℤ R) = algebraMap ℤ S := Subsingleton.elim _ _
  rw [← heq]
  exact Polynomial.hom_eval₂ p (algebraMap ℤ R) f x

private lemma finrank_intermediateField_le {K : Type*} [Field K] [NumberField K]
    (E : IntermediateField ℚ K) : Module.finrank ℚ E ≤ Module.finrank ℚ K := by
  have hmul : Module.finrank ℚ E * Module.finrank E K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ E K
  have hpos : 1 ≤ Module.finrank E K := Module.finrank_pos
  nlinarith

/-- Embedding invariance of `weilHeight` for algebraic integers. -/
theorem weilHeight_map_of_isIntegral {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (ι : K →+* L) {x : K} (hx : IsIntegral ℤ x) :
    weilHeight (ι x) = weilHeight x := by
  classical
  have hxL : IsIntegral ℤ (ι x) := isIntegral_int_map_ringHom ι hx
  rw [weilHeight_eq_sum_embeddings_of_isIntegral hxL,
      weilHeight_eq_sum_embeddings_of_isIntegral hx]
  let : Algebra K L := ι.toAlgebra
  have hfinKL : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hsepKL : Algebra.IsSeparable K L := inferInstance
  have hmul_rank : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
    (Module.finrank_mul_finrank ℚ K L).symm
  have hsum_eq : ∑ ψ : L →+* ℂ, Real.log (max 1 ‖ψ (ι x)‖) =
      (Module.finrank K L : ℝ) * ∑ φ : K →+* ℂ, Real.log (max 1 ‖φ x‖) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp ι)
      (fun ψ => Real.log (max 1 ‖ψ (ι x)‖)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hcongr : ∑ ψ ∈ Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp ι = φ),
        Real.log (max 1 ‖ψ (ι x)‖) =
        ∑ _ψ ∈ Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp ι = φ),
        Real.log (max 1 ‖φ x‖) := by
      refine Finset.sum_congr rfl fun ψ hψ => ?_
      have hψeq : ψ (ι x) = φ x := by
        have := (Finset.mem_filter.mp hψ).2
        exact congrArg (fun f : K →+* ℂ => f x) this
      rw [hψeq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let : Algebra K ℂ := φ.toAlgebra
    let e : {ψ : L →+* ℂ // ψ.comp ι = φ} ≃ (L →ₐ[K] ℂ) :=
      { toFun := fun ψ =>
          { toRingHom := ψ.1
            commutes' := fun k => by
              change ψ.1 (ι k) = φ k
              exact congrArg (fun f : K →+* ℂ => f k) ψ.2 }
        invFun := fun f => ⟨f.toRingHom, by
          ext k; exact f.commutes k⟩
        left_inv := fun ψ => by ext; rfl
        right_inv := fun f => by ext; rfl }
    have hcard : (Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp ι = φ)).card =
        Module.finrank K L := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card K L ℂ]
    exact_mod_cast hcard
  rw [hsum_eq, hmul_rank, Nat.cast_mul]
  have hKL_pos : (Module.finrank K L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have hK_pos : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_rat_pos K).ne'
  field_simp

/-- Two algebraic integers with the same minimal polynomial over `ℚ` have the same Weil height. -/
theorem weilHeight_eq_of_minpoly_eq {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] {x : K} {y : L}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (hmin : minpoly ℚ x = minpoly ℚ y) :
    weilHeight x = weilHeight y := by
  have haux : ∀ (E : IntermediateField ℚ K) (F : IntermediateField ℚ L)
      [NumberField E] [NumberField F] (x' : E) (y' : F),
      (x' : K) = x → (y' : L) = y →
      (E ≃ₐ[ℚ] F) →
      (∃ e : E ≃ₐ[ℚ] F, e x' = y') →
      weilHeight x = weilHeight y := by
    intro E F _ _ x' y' hx' hy' _ ⟨e, he⟩
    have hx'_int : IsIntegral ℤ x' :=
      isIntegral_int_of_injective E.val.toRingHom E.val.injective
        (by rw [show E.val.toRingHom x' = x from hx']; exact hx)
    have hy'_int : IsIntegral ℤ y' :=
      isIntegral_int_of_injective F.val.toRingHom F.val.injective
        (by rw [show F.val.toRingHom y' = y from hy']; exact hy)
    have h1 : weilHeight x = weilHeight x' := by
      rw [← hx']; exact weilHeight_map_of_isIntegral E.val.toRingHom hx'_int
    have h2 : weilHeight y = weilHeight y' := by
      rw [← hy']; exact weilHeight_map_of_isIntegral F.val.toRingHom hy'_int
    rw [h1, h2, ← he]
    exact (weilHeight_map_of_isIntegral e.toRingHom hx'_int).symm
  have hx_intQ : IsIntegral ℚ x := hx.tower_top
  have hy_intQ : IsIntegral ℚ y := hy.tower_top
  let pbX := IntermediateField.adjoin.powerBasis hx_intQ
  let pbY := IntermediateField.adjoin.powerBasis hy_intQ
  have hmin' : minpoly ℚ pbX.gen = minpoly ℚ pbY.gen := by
    have hgx : minpoly ℚ pbX.gen = minpoly ℚ x :=
      (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({x} : Set K)).val
        (IntermediateField.adjoin ℚ ({x} : Set K)).val.injective pbX.gen).symm
    have hgy : minpoly ℚ pbY.gen = minpoly ℚ y :=
      (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({y} : Set L)).val
        (IntermediateField.adjoin ℚ ({y} : Set L)).val.injective pbY.gen).symm
    rw [hgx, hgy, hmin]
  let e := pbX.equivOfMinpoly pbY hmin'
  have he : e pbX.gen = pbY.gen := pbX.equivOfMinpoly_gen pbY hmin'
  exact @haux (IntermediateField.adjoin ℚ ({x} : Set K))
    (IntermediateField.adjoin ℚ ({y} : Set L)) NumberField.mk NumberField.mk
    pbX.gen pbY.gen rfl rfl e ⟨e, he⟩

end WeilHeight

section KroneckerNorthcott

private lemma coeff_prod_X_sub_C_le {s : Multiset ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ r ∈ s, ‖r‖ ≤ R) :
    ∀ i, ‖((s.map (fun r => X - C r)).prod).coeff i‖ ≤ (2 * R) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    intro i
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    let P : ℂ[X] := (s.map (fun r => X - C r)).prod
    have hmul : (X - C a) * P = X * P - C a * P := sub_mul X (C a) P
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases i with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      simp only [zero_sub, norm_neg, norm_mul]
      calc ‖a‖ * ‖P.coeff 0‖ ≤ R * (2 * R) ^ s.card :=
            mul_le_mul ha (ih' 0) (norm_nonneg _) (by linarith)
        _ ≤ (2 * R) * (2 * R) ^ s.card := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * R) ^ (s.card + 1) := by rw [pow_succ']
    | succ i =>
      rw [Polynomial.coeff_X_mul]
      calc ‖P.coeff i - a * P.coeff (i + 1)‖
          ≤ ‖P.coeff i‖ + ‖a‖ * ‖P.coeff (i + 1)‖ := by
            calc ‖P.coeff i - a * P.coeff (i + 1)‖
                ≤ ‖P.coeff i‖ + ‖a * P.coeff (i + 1)‖ := norm_sub_le _ _
              _ = ‖P.coeff i‖ + ‖a‖ * ‖P.coeff (i + 1)‖ := by rw [norm_mul]
        _ ≤ (2 * R) ^ s.card + R * (2 * R) ^ s.card :=
            add_le_add (ih' i) (mul_le_mul ha (ih' (i + 1)) (norm_nonneg _) (by linarith))
        _ ≤ (2 * R) * (2 * R) ^ s.card := by
            have hpos : 0 ≤ (2 * R) ^ s.card := by positivity
            nlinarith
        _ = (2 * R) ^ (s.card + 1) := by rw [pow_succ']

/-- Bound on coefficients of `minpoly ℤ x` in terms of `deg(minpoly ℚ x)` and `weilHeight x`. -/
lemma minpoly_int_coeff_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) {H : ℝ} (hH : weilHeight x ≤ H) (_hH0 : 0 ≤ H) :
    let D := (minpoly ℚ x).natDegree
    ∀ i, |((minpoly ℤ x).coeff i : ℝ)| ≤ (2 * Real.exp ((D : ℝ) * H)) ^ D := by
  intro D i
  have hxQ : IsIntegral ℚ x := hx.tower_top
  have hR_bound_E : ∀ (E : IntermediateField ℚ K) [NumberField E] (x' : E),
      (x' : K) = x → Module.finrank ℚ E = D →
      ∀ φ : E →+* ℂ, ‖φ x'‖ ≤ Real.exp ((D : ℝ) * H) := by
    intro E _ x' hx' hdegE φ
    have hx'_int : IsIntegral ℤ x' :=
      isIntegral_int_of_injective E.val.toRingHom E.val.injective
        (by rw [show E.val.toRingHom x' = x from hx']; exact hx)
    have hheight' : weilHeight x' ≤ H := by
      have : weilHeight x = weilHeight x' := by
        rw [← hx']; exact weilHeight_map_of_isIntegral E.val.toRingHom hx'_int
      linarith
    have hlog : Real.log (max 1 ‖φ x'‖) ≤ (D : ℝ) * weilHeight x' := by
      rw [weilHeight_eq_sum_embeddings_of_isIntegral hx'_int, hdegE]
      have hDpos : (0 : ℝ) < (D : ℝ) := by
        rw [← hdegE]; exact finrank_rat_pos E
      rw [← mul_assoc, mul_one_div_cancel hDpos.ne', one_mul]
      exact Finset.single_le_sum (fun ψ _ => log_max_one_nonneg ‖ψ x'‖) (Finset.mem_univ φ)
    have hlog' : Real.log (max 1 ‖φ x'‖) ≤ (D : ℝ) * H := by
      have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlog'
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))] at hexp
    exact (le_max_right 1 _).trans hexp
  have hmap_rat : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hmap_C : (minpoly ℤ x).map (Int.castRingHom ℂ) = (minpoly ℚ x).map (algebraMap ℚ ℂ) := by
    rw [hmap_rat, Polynomial.map_map]
    congr 1
  have hsplit : Polynomial.Splits ((minpoly ℚ x).map (algebraMap ℚ ℂ)) :=
    IsAlgClosed.splits _
  have hmonic : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic hxQ).map _
  have hprod_roots : (minpoly ℚ x).map (algebraMap ℚ ℂ) =
      (((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots.map (fun r => X - C r)).prod :=
    hsplit.eq_prod_roots_of_monic hmonic
  have hcard_roots : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots.card = D := by
    have h := hsplit.natDegree_eq_card_roots
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h
    exact h.symm
  have hroots_le : ∀ r ∈ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots,
      ‖r‖ ≤ Real.exp ((D : ℝ) * H) := by
    intro r hr
    have hne : (minpoly ℚ x).map (algebraMap ℚ ℂ) ≠ 0 :=
      ((minpoly.monic hxQ).map _).ne_zero
    have hmem : r ∈ (minpoly ℚ x).rootSet ℂ := by
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hxQ), Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots hne).mp hr
    let E := IntermediateField.adjoin ℚ ({x} : Set K)
    let x' : E := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
    have hmin_eq : minpoly ℚ x' = minpoly ℚ x :=
      (minpoly.algHom_eq E.val E.val.injective x').symm
    have hmem' : r ∈ Set.range (fun φ : E →+* ℂ => φ x') := by
      have : NumberField E := NumberField.mk
      rw [NumberField.Embeddings.range_eval_eq_rootSet_minpoly E ℂ x', hmin_eq]
      exact hmem
    obtain ⟨φ, rfl⟩ := hmem'
    exact @hR_bound_E E NumberField.mk x' rfl (IntermediateField.adjoin.finrank hxQ) φ
  have hcoeff_C := coeff_prod_X_sub_C_le (Real.one_le_exp (by positivity)) hroots_le i
  rw [← hprod_roots, hcard_roots, ← hmap_C] at hcoeff_C
  rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast] at hcoeff_C
  simpa using hcoeff_C

lemma finite_monic_int_polys_bounded (D₀ M₀ : ℕ) :
    {f : ℤ[X] | f.Monic ∧ f.natDegree ≤ D₀ ∧ ∀ i, |f.coeff i| ≤ (M₀ : ℤ)}.Finite := by
  let S : Set ℤ[X] := {f : ℤ[X] | f.Monic ∧ f.natDegree ≤ D₀ ∧ ∀ i, |f.coeff i| ≤ (M₀ : ℤ)}
  let B : Set ℤ := Set.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hB : B.Finite := Set.finite_Icc _ _
  let F : Set (Fin (D₀ + 1) → ℤ) := Set.pi Set.univ (fun _ => B)
  have hF : F.Finite := Set.Finite.pi (fun _ => hB)
  let φ : ℤ[X] → (Fin (D₀ + 1) → ℤ) := fun f i => f.coeff i
  have hsub : φ '' S ⊆ F := by
    rintro _ ⟨f, hf, rfl⟩ i _
    exact abs_le.mp (hf.2.2 i)
  refine Set.Finite.of_finite_image (f := φ) (hF.subset hsub) ?_
  intro f hf g hg hfg
  ext i
  by_cases hi : i ≤ D₀
  · exact congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩
  · have hf0 : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.2.1 (by omega))
    have hg0 : g.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.2.1 (by omega))
    rw [hf0, hg0]

private lemma minpoly_int_natDegree_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) :
    (minpoly ℤ x).natDegree = (minpoly ℚ x).natDegree := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]

/-- **Kronecker's Theorem**: A nonzero element `x` in a number field with `weilHeight x = 0`
is a root of unity (`IsOfFinOrder x`). -/
theorem weilHeight_pos_of_not_isOfFinOrder {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hnot : ¬ IsOfFinOrder x) :
    0 < weilHeight x := by
  classical
  rcases lt_or_eq_of_le (weilHeight_nonneg x) with hpos | hzero
  · exact hpos
  exfalso
  have hzero' : weilHeight x = 0 := hzero.symm
  have hx_int : IsIntegral ℤ x := by
    by_contra hni
    have hge := weilHeight_ge_log_two_div_finrank_of_not_isIntegral hni
    have hpos : 0 < Real.log 2 / (Module.finrank ℚ K : ℝ) :=
      div_pos (Real.log_pos one_lt_two) (finrank_rat_pos K)
    linarith
  let D₀ := Module.finrank ℚ K
  let M₀ := 2 ^ D₀
  let S := {f : ℤ[X] | f.Monic ∧ f.natDegree ≤ D₀ ∧ ∀ i, |f.coeff i| ≤ (M₀ : ℤ)}
  have hS_fin : S.Finite := finite_monic_int_polys_bounded D₀ M₀
  have hmem : ∀ n : ℕ, minpoly ℤ (x ^ n) ∈ S := by
    intro n
    have hxn_int : IsIntegral ℤ (x ^ n) := hx_int.pow n
    have hxn_h : weilHeight (x ^ n) = 0 := by rw [weilHeight_pow, hzero', mul_zero]
    have hdeg_le : (minpoly ℚ (x ^ n)).natDegree ≤ D₀ := by
      rw [← IntermediateField.adjoin.finrank hxn_int.tower_top]
      exact finrank_intermediateField_le _
    refine ⟨minpoly.monic hxn_int, (minpoly_int_natDegree_eq hxn_int).le.trans hdeg_le, fun i => ?_⟩
    have hc := minpoly_int_coeff_le hxn_int (le_of_eq hxn_h) le_rfl i
    simp only [mul_zero, Real.exp_zero, mul_one] at hc
    have hpow_le : (2 : ℝ) ^ (minpoly ℚ (x ^ n)).natDegree ≤ (M₀ : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hdeg_le
    have hc' : |((minpoly ℤ (x ^ n)).coeff i : ℝ)| ≤ (M₀ : ℝ) := hc.trans hpow_le
    exact_mod_cast hc'
  have hrange_fin : (Set.range (fun n : ℕ => x ^ n)).Finite := by
    refine (hS_fin.biUnion (fun f _ =>
      ((f.map (Int.castRingHom K)).roots.toFinset : Set K).toFinite)).subset ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    refine ⟨minpoly ℤ (x ^ n), hmem n, ?_⟩
    rw [Polynomial.mem_roots ((minpoly.monic (hx_int.pow n)).map _).ne_zero]
    change ((minpoly ℤ (x ^ n)).map (Int.castRingHom K)).eval (x ^ n) = 0
    rw [← Polynomial.eval₂_eq_eval_map]
    exact minpoly.aeval ℤ (x ^ n)
  have hnot_inj : ¬ Function.Injective (fun n : ℕ => x ^ n) := fun hinj => by
    have huniv : (Set.univ : Set ℕ) = (fun n : ℕ => x ^ n) ⁻¹' Set.range (fun n : ℕ => x ^ n) := by
      ext n; simp
    exact Set.infinite_univ (huniv ▸ hrange_fin.preimage hinj.injOn)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨m, n, heq, hne⟩ := hnot_inj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : x ^ (n - m) = 1 := by
      have h1 : x ^ m * x ^ (n - m) = x ^ m * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]; exact heq.symm
      exact mul_left_cancel₀ (pow_ne_zero m hx0) h1
    exact hnot (isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, hpow⟩)
  · have hpow : x ^ (m - n) = 1 := by
      have h1 : x ^ n * x ^ (m - n) = x ^ n * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]; exact heq
      exact mul_left_cancel₀ (pow_ne_zero n hx0) h1
    exact hnot (isOfFinOrder_iff_pow_eq_one.mpr ⟨m - n, Nat.sub_pos_of_lt hgt, hpow⟩)

/-- **Small-degree Northcott uniform lower bound**: for any fixed degree bound `D₀`, there is
`c₀ > 0` bounding `weilHeight ξ` below for all nonzero non-root-of-unity algebraic integers `ξ`
with `deg(minpoly ℚ ξ) ≤ D₀`. -/
theorem dobrowolski_small_degree (D₀ : ℕ) :
    ∃ c₀ > 0, ∀ (K : Type) [Field K] [NumberField K] (ξ : K),
      IsIntegral ℤ ξ → ξ ≠ 0 → ¬ IsOfFinOrder ξ →
      (minpoly ℚ ξ).natDegree ≤ D₀ → c₀ ≤ weilHeight ξ := by
  let M₀ := Nat.ceil ((2 * Real.exp (D₀ : ℝ)) ^ D₀)
  let S := {f : ℤ[X] | f.Monic ∧ f.natDegree ≤ D₀ ∧ ∀ i, |f.coeff i| ≤ (M₀ : ℤ)}
  have hS_fin : S.Finite := finite_monic_int_polys_bounded D₀ M₀
  let P : ℤ[X] → Prop := fun f =>
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ξ : K),
      IsIntegral ℤ ξ ∧ ξ ≠ 0 ∧ ¬ IsOfFinOrder ξ ∧ minpoly ℤ ξ = f
  classical
  let val : ℤ[X] → ℝ := fun f =>
    if h : P f then
      let _ := h.choose_spec.choose
      let _ := h.choose_spec.choose_spec.choose
      weilHeight h.choose_spec.choose_spec.choose_spec.choose
    else 1
  have hval_pos : ∀ f, 0 < val f := by
    intro f
    simp only [val]
    split_ifs with h
    · let _ := h.choose_spec.choose
      let _ := h.choose_spec.choose_spec.choose
      exact weilHeight_pos_of_not_isOfFinOrder
        h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    · exact zero_lt_one
  let T : Finset ℝ := insert 1 (hS_fin.toFinset.image val)
  have hT_ne : T.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let c₀ := T.min' hT_ne
  have hc₀_pos : 0 < c₀ := by
    have hmem : c₀ ∈ T := Finset.min'_mem T hT_ne
    simp only [T, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h1 | ⟨f, _, h2⟩
    · rw [h1]; exact zero_lt_one
    · rw [← h2]; exact hval_pos f
  refine ⟨c₀, hc₀_pos, fun K _ _ ξ hξ_int hξ0 hnot hdeg => ?_⟩
  by_cases hle1 : weilHeight ξ ≤ 1
  · have hf_mem : minpoly ℤ ξ ∈ S := by
      refine ⟨minpoly.monic hξ_int, (minpoly_int_natDegree_eq hξ_int).le.trans hdeg, fun i => ?_⟩
      have hc := minpoly_int_coeff_le hξ_int hle1 zero_le_one i
      simp only [mul_one] at hc
      have h1 : (2 * Real.exp ((minpoly ℚ ξ).natDegree : ℝ)) ^ (minpoly ℚ ξ).natDegree ≤
          (2 * Real.exp (D₀ : ℝ)) ^ D₀ := by
        have hbase : 2 * Real.exp ((minpoly ℚ ξ).natDegree : ℝ) ≤ 2 * Real.exp (D₀ : ℝ) := by
          gcongr
        have h1le : 1 ≤ 2 * Real.exp (D₀ : ℝ) := by
          have : 1 ≤ Real.exp (D₀ : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
          linarith
        calc (2 * Real.exp ((minpoly ℚ ξ).natDegree : ℝ)) ^ (minpoly ℚ ξ).natDegree
            ≤ (2 * Real.exp (D₀ : ℝ)) ^ (minpoly ℚ ξ).natDegree :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ ≤ (2 * Real.exp (D₀ : ℝ)) ^ D₀ :=
              pow_le_pow_right₀ h1le hdeg
      have hc' : |((minpoly ℤ ξ).coeff i : ℝ)| ≤ (M₀ : ℝ) :=
        (hc.trans h1).trans (Nat.le_ceil _)
      exact_mod_cast hc'
    have hP : P (minpoly ℤ ξ) := ⟨K, inferInstance, inferInstance, ξ, hξ_int, hξ0, hnot, rfl⟩
    have hval_eq : val (minpoly ℤ ξ) = weilHeight ξ := by
      simp only [val, dite_eq_left hP]
      let _ : Field hP.choose := hP.choose_spec.choose
      let _ : NumberField hP.choose := hP.choose_spec.choose_spec.choose
      have hspec := hP.choose_spec.choose_spec.choose_spec.choose_spec
      have hmin_rat : minpoly ℚ hP.choose_spec.choose_spec.choose_spec.choose = minpoly ℚ ξ := by
        rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hspec.1,
            minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hξ_int, hspec.2.2.2]
      exact weilHeight_eq_of_minpoly_eq hspec.1 hξ_int hmin_rat
    rw [← hval_eq]
    exact Finset.min'_le T _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem val (hS_fin.mem_toFinset.mpr hf_mem)))
  · have hc₀_le1 : c₀ ≤ 1 := Finset.min'_le T 1 (Finset.mem_insert_self 1 _)
    linarith

end KroneckerNorthcott

section AuxiliaryPolynomial

/-- If `aeval ξ (derivative^[j] f) = 0` for all `j < m` where `f ∈ ℚ[X]` and `ξ` is algebraic
over `ℚ`, then `(minpoly ℚ ξ) ^ m ∣ f`. -/
lemma minpoly_pow_dvd_of_iterate_derivative_aeval_zero {K : Type*} [Field K] [CharZero K]
    [Algebra ℚ K] {ξ : K} (hξ : IsIntegral ℚ ξ) :
    ∀ (m : ℕ) (f : ℚ[X]),
      (∀ j < m, Polynomial.aeval ξ (Polynomial.derivative^[j] f) = 0) →
      (minpoly ℚ ξ) ^ m ∣ f := by
  intro m
  induction m with
  | zero =>
    intro f _
    simp
  | succ m ih =>
    intro f hf
    have h0 : Polynomial.aeval ξ f = 0 := hf 0 (Nat.zero_lt_succ m)
    have hdvd1 : minpoly ℚ ξ ∣ f := minpoly.dvd ℚ ξ h0
    obtain ⟨Q, rfl⟩ := hdvd1
    have hQ : ∀ j < m, Polynomial.aeval ξ (Polynomial.derivative^[j] Q) = 0 := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        have hstep := hf (j + 1) (Nat.succ_lt_succ hj)
        rw [Polynomial.iterate_derivative_mul] at hstep
        rw [map_sum] at hstep
        have hterm : ∀ k ∈ Finset.range (j + 1).succ, k ≠ j →
            Polynomial.aeval ξ ((j + 1).choose k •
              (Polynomial.derivative^[j + 1 - k] (minpoly ℚ ξ) *
               Polynomial.derivative^[k] Q)) = 0 := by
          intro k hk hnej
          have hk_le : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [map_nsmul, map_mul]
          rcases eq_or_ne k (j + 1) with rfl | hk_lt
          · simp [minpoly.aeval ℚ ξ]
          · have hlt : k < j := by omega
            have hQ0 := ihj k hlt (lt_trans hlt hj)
            rw [hQ0, mul_zero, smul_zero]
        rw [Finset.sum_eq_single j (fun k hk hne => hterm k hk hne)
          (fun h => (h (Finset.mem_range.mpr (by omega))).elim)] at hstep
        have hsub1 : j + 1 - j = 1 := by omega
        rw [hsub1, Function.iterate_one, Nat.choose_succ_self_right, map_nsmul, map_mul,
          nsmul_eq_mul] at hstep
        have hsep : (minpoly ℚ ξ).Separable :=
          (minpoly.irreducible hξ).separable
        have hderiv_ne : Polynomial.aeval ξ (Polynomial.derivative (minpoly ℚ ξ)) ≠ 0 := by
          intro hzero
          have hdvd_d : minpoly ℚ ξ ∣ Polynomial.derivative (minpoly ℚ ξ) :=
            minpoly.dvd ℚ ξ hzero
          have hcop : IsCoprime (minpoly ℚ ξ) (Polynomial.derivative (minpoly ℚ ξ)) := hsep
          have hu : IsUnit (minpoly ℚ ξ) := hcop.isUnit_of_dvd' (dvd_refl _) hdvd_d
          exact (minpoly.irreducible hξ).not_isUnit hu
        have hj1_ne : ((j + 1 : ℕ) : K) ≠ 0 := by positivity
        rcases mul_eq_zero.mp hstep with hnat | hmul
        · exact (hj1_ne hnat).elim
        · rcases mul_eq_zero.mp hmul with hder | hdone
          · exact (hderiv_ne hder).elim
          · exact hdone
    obtain ⟨R, hR⟩ := ih Q hQ
    refine ⟨R, ?_⟩
    rw [hR, pow_succ']
    ring

private lemma iterate_derivative_X_pow_coeff (i j : ℕ) :
    Polynomial.derivative^[j] ((X : ℚ[X]) ^ i) =
      C ((Nat.factorial j * i.choose j : ℕ) : ℚ) * X ^ (i - j) := by
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_factorial_mul_choose]

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k ≤ Nat.factorial k * n.choose k :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n k)

private lemma iterate_derivative_finset_sum {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (j : ℕ) :
    Polynomial.derivative^[j] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[j] (f i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Function.iterate_succ_apply' Polynomial.derivative j (f i)).symm

/-- **Complex Siegel's Lemma for Dobrowolski**: constructs a nonzero polynomial `F : ℤ[X]`
of degree `≤ N = k * m * D`, divisible by `(minpoly ℤ ξ) ^ m` in `ℤ[X]`, with all coefficients
bounded by `B = ⌈(5 (N+1) N^m)^{1/(k-1)} * exp(N h / (k-1))⌉`. -/
theorem exists_auxiliary_poly_dobrowolski {K : Type*} [Field K] [NumberField K]
    {ξ : K} (hξ_int : IsIntegral ℤ ξ) (hξ0 : ξ ≠ 0)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    let D := Module.finrank ℚ K
    let N := k * m * D
    let B := Nat.ceil ((5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
      Real.exp ((N : ℝ) * weilHeight ξ / ((k - 1 : ℕ) : ℝ)))
    ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree ≤ N ∧
      (∀ i, |(F.coeff i : ℝ)| ≤ (B : ℝ)) ∧
      (minpoly ℤ ξ) ^ m ∣ F := by
  classical
  intro D N B
  have hD_pos : 1 ≤ D := Module.finrank_pos (R := ℚ) (M := K)
  have hN_pos : 1 ≤ N := by
    have : 1 * 1 * 1 ≤ k * m * D := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hm) hD_pos
    simpa [N] using this
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hB_pos : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
      apply Real.one_le_rpow _ (by positivity)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have hNm : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
      nlinarith
    have h2 : (1 : ℝ) ≤ Real.exp ((N : ℝ) * weilHeight ξ / ((k - 1 : ℕ) : ℝ)) :=
      Real.one_le_exp (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (weilHeight_nonneg ξ)) hkm1_pos.le)
    have h3 : (1 : ℝ) ≤ (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
        Real.exp ((N : ℝ) * weilHeight ξ / ((k - 1 : ℕ) : ℝ)) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  let L : InfinitePlace K → ℝ := fun w =>
    (N + 1 : ℝ) * (B : ℝ) * (N : ℝ) ^ m * (max 1 (w ξ)) ^ N
  have hL_ge_one : ∀ w : InfinitePlace K, 1 ≤ L w := by
    intro w
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have hNm : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
    have hw1 : (1 : ℝ) ≤ (max 1 (w ξ)) ^ N := one_le_pow₀ (le_max_left 1 _)
    have hprod1 : (1 : ℝ) ≤ (N + 1 : ℝ) * (B : ℝ) := by nlinarith
    have hprod2 : (1 : ℝ) ≤ (N + 1 : ℝ) * (B : ℝ) * (N : ℝ) ^ m :=
      one_le_mul_of_one_le_of_one_le hprod1 hNm
    exact one_le_mul_of_one_le_of_one_le hprod2 hw1
  let M : InfinitePlace K → ℕ := fun w => Nat.floor (4 * L w) + 1
  have hM_gt : ∀ w, 4 * L w < (M w : ℝ) := fun w => by
    have := Nat.lt_floor_add_one (4 * L w)
    exact_mod_cast this
  have hM_le : ∀ w, (M w : ℝ) ≤ 5 * L w := fun w => by
    have hfl : (Nat.floor (4 * L w) : ℝ) ≤ 4 * L w :=
      Nat.floor_le (by linarith [hL_ge_one w])
    have h1 := hL_ge_one w
    push_cast [M]
    linarith
  have hM_pos : ∀ w, 0 < M w := fun w => Nat.succ_pos _
  let z : (Fin (N + 1) → Fin (B + 1)) → Fin m → InfinitePlace K → ℂ := fun c j w =>
    ∑ i : Fin (N + 1), ((c i : ℕ) : ℂ) * ((i.val.choose j.val : ℕ) : ℂ) *
      (w.embedding ξ) ^ i.val
  have hz_norm_le : ∀ c j w, ‖z c j w‖ ≤ L w := by
    intro c j w
    calc ‖z c j w‖
        ≤ ∑ i : Fin (N + 1), ‖((c i : ℕ) : ℂ) * ((i.val.choose j.val : ℕ) : ℂ) *
            (w.embedding ξ) ^ i.val‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (N + 1), (B : ℝ) * (N : ℝ) ^ m * (max 1 (w ξ)) ^ N := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [norm_mul, norm_pow, Complex.norm_natCast, InfinitePlace.norm_embedding_eq]
          have hc_le : ((c i : ℕ) : ℝ) ≤ (B : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (c i).isLt
          have hch_le : ((i.val.choose j.val : ℕ) : ℝ) ≤ (N : ℝ) ^ m := by
            have h1 : i.val.choose j.val ≤ i.val ^ j.val := choose_le_pow i.val j.val
            have h2 : i.val ^ j.val ≤ N ^ j.val := Nat.pow_le_pow_left (Nat.lt_succ_iff.mp i.isLt) _
            have h3 : N ^ j.val ≤ N ^ m := Nat.pow_le_pow_right hN_pos j.isLt.le
            exact_mod_cast (h1.trans (h2.trans h3))
          have hw_le : (w ξ) ^ i.val ≤ (max 1 (w ξ)) ^ N := by
            calc (w ξ) ^ i.val ≤ (max 1 (w ξ)) ^ i.val :=
                  pow_le_pow_left₀ (apply_nonneg w ξ) (le_max_right 1 _) _
              _ ≤ (max 1 (w ξ)) ^ N :=
                  pow_le_pow_right₀ (le_max_left 1 _) (Nat.lt_succ_iff.mp i.isLt)
          have h12 : ((c i : ℕ) : ℝ) * ((i.val.choose j.val : ℕ) : ℝ) ≤ (B : ℝ) * (N : ℝ) ^ m :=
            mul_le_mul hc_le hch_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact mul_le_mul h12 hw_le (pow_nonneg (apply_nonneg w ξ) _) (by positivity)
      _ = L w := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, L]
          push_cast; ring
  let bucket : ∀ w : InfinitePlace K, ℝ → Fin (M w) := fun w r =>
    let idx := Nat.floor ((r + L w) * (M w : ℝ) / (2 * L w))
    ⟨min idx (M w - 1), by have := hM_pos w; omega⟩
  have hbucket_close : ∀ w r₁ r₂, |r₁| ≤ L w → |r₂| ≤ L w →
      bucket w r₁ = bucket w r₂ → |r₁ - r₂| ≤ 1 / 2 := by
    intro w r₁ r₂ hr₁ hr₂ hbeq
    have hLpos : 0 < L w := lt_of_lt_of_le zero_lt_one (hL_ge_one w)
    have hMpos : (0 : ℝ) < (M w : ℝ) := by exact_mod_cast hM_pos w
    have hscale_pos : 0 < (M w : ℝ) / (2 * L w) := div_pos hMpos (by linarith)
    let f : ℝ → ℝ := fun r => (r + L w) * (M w : ℝ) / (2 * L w)
    have hf_nonneg : ∀ r, |r| ≤ L w → 0 ≤ f r := fun r hr => by
      have : 0 ≤ r + L w := by linarith [(abs_le.mp hr).1]
      exact div_nonneg (mul_nonneg this hMpos.le) (by linarith)
    have hf_le : ∀ r, |r| ≤ L w → f r ≤ (M w : ℝ) := fun r hr => by
      have hle : r + L w ≤ 2 * L w := by linarith [(abs_le.mp hr).2]
      calc (r + L w) * (M w : ℝ) / (2 * L w)
          ≤ (2 * L w) * (M w : ℝ) / (2 * L w) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hMpos.le) (by linarith)
        _ = (M w : ℝ) := mul_div_cancel_left₀ _ (by linarith)
    have hval : min (Nat.floor (f r₁)) (M w - 1) = min (Nat.floor (f r₂)) (M w - 1) :=
      congrArg Fin.val hbeq
    have hf_diff1 : |f r₁ - f r₂| ≤ 1 := by
      have hbound : ∀ r, |r| ≤ L w →
          ((min (Nat.floor (f r)) (M w - 1) : ℕ) : ℝ) ≤ f r ∧
          f r ≤ ((min (Nat.floor (f r)) (M w - 1) : ℕ) : ℝ) + 1 := by
        intro r hr
        by_cases hlt : Nat.floor (f r) < M w
        · rw [min_eq_left (by omega : Nat.floor (f r) ≤ M w - 1)]
          exact ⟨Nat.floor_le (hf_nonneg r hr), (Nat.lt_floor_add_one (f r)).le⟩
        · have hge : M w ≤ Nat.floor (f r) := by omega
          have hfl_le : (Nat.floor (f r) : ℝ) ≤ f r := Nat.floor_le (hf_nonneg r hr)
          have hfr_eq : f r = (M w : ℝ) := le_antisymm (hf_le r hr)
            (le_trans (by exact_mod_cast hge) hfl_le)
          rw [min_eq_right (by omega : M w - 1 ≤ Nat.floor (f r)), hfr_eq]
          have hM1 : ((M w - 1 : ℕ) : ℝ) + 1 = (M w : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (hM_pos w)
          constructor <;> linarith
      obtain ⟨h1a, h1b⟩ := hbound r₁ hr₁
      obtain ⟨h2a, h2b⟩ := hbound r₂ hr₂
      rw [hval] at h1a h1b
      rw [abs_le]
      constructor <;> linarith
    have heq : f r₁ - f r₂ = (r₁ - r₂) * ((M w : ℝ) / (2 * L w)) := by
      simp only [f]; ring
    rw [heq, abs_mul, abs_of_pos hscale_pos] at hf_diff1
    have hgt2 : (2 : ℝ) < (M w : ℝ) / (2 * L w) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith [hM_gt w]
    nlinarith [abs_nonneg (r₁ - r₂)]
  -- Non-dependent target space split by real vs complex infinite places
  let Target :=
    (Fin m → ∀ w : {w : InfinitePlace K // w.IsReal}, Fin (M w.1)) ×
    (Fin m → ∀ w : {w : InfinitePlace K // w.IsComplex}, Fin (M w.1) × Fin (M w.1))
  let Φ : (Fin (N + 1) → Fin (B + 1)) → Target := fun c =>
    (fun j w => bucket w.1 (z c j w.1).re,
     fun j w => (bucket w.1 (z c j w.1).re, bucket w.1 (z c j w.1).im))
  have hcard_Target : Fintype.card Target = (∏ w : InfinitePlace K, M w ^ w.mult) ^ m := by
    simp only [Target, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin]
    rw [← mul_pow, InfinitePlace.prod_eq_prod_mul_prod (fun w => M w ^ w.mult)]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun w _ => ?_
      simp [InfinitePlace.mult, w.2]
    · refine Finset.prod_congr rfl fun w _ => ?_
      have hnot : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
      simp [InfinitePlace.mult, hnot, pow_two]
  have hcard_lt : Fintype.card Target < Fintype.card (Fin (N + 1) → Fin (B + 1)) := by
    rw [hcard_Target, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    suffices hR : ((∏ w : InfinitePlace K, M w ^ w.mult) ^ m : ℝ) < ((B + 1 : ℝ) ^ (N + 1)) by
      exact_mod_cast hR
    have hprod_le : (∏ w : InfinitePlace K, (M w : ℝ) ^ w.mult) ≤
        (5 * (N + 1 : ℝ) * (N : ℝ) ^ m * (B : ℝ)) ^ D *
          Real.exp ((N : ℝ) * (D : ℝ) * weilHeight ξ) := by
      calc ∏ w : InfinitePlace K, (M w : ℝ) ^ w.mult
          ≤ ∏ w : InfinitePlace K, (5 * L w) ^ w.mult := by
            gcongr with w
            exact hM_le w
        _ = ∏ w : InfinitePlace K,
              ((5 * (N + 1 : ℝ) * (N : ℝ) ^ m * (B : ℝ)) ^ w.mult *
                ((max 1 (w ξ)) ^ w.mult) ^ N) := by
            refine Finset.prod_congr rfl fun w _ => ?_
            simp only [L]
            have : 5 * ((N + 1 : ℝ) * (B : ℝ) * (N : ℝ) ^ m * (max 1 (w ξ)) ^ N) =
                (5 * (N + 1 : ℝ) * (N : ℝ) ^ m * (B : ℝ)) * (max 1 (w ξ)) ^ N := by ring
            rw [this, mul_pow, ← pow_mul, mul_comm N w.mult, pow_mul]
        _ = (∏ w : InfinitePlace K, (5 * (N + 1 : ℝ) * (N : ℝ) ^ m * (B : ℝ)) ^ w.mult) *
              (∏ w : InfinitePlace K, (max 1 (w ξ)) ^ w.mult) ^ N := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow]
        _ = (5 * (N + 1 : ℝ) * (N : ℝ) ^ m * (B : ℝ)) ^ D *
              Real.exp ((N : ℝ) * (D : ℝ) * weilHeight ξ) := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              prod_max_one_eq_exp_of_isIntegral hξ_int, ← Real.exp_natCast_mul]
            congr 2; ring
    have hB_ge : (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
        Real.exp ((N : ℝ) * weilHeight ξ / ((k - 1 : ℕ) : ℝ)) ≤ (B : ℝ) := Nat.le_ceil _
    have hB_pow : (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (m * D) *
        Real.exp ((N : ℝ) * (m : ℝ) * (D : ℝ) * weilHeight ξ) ≤
        (B : ℝ) ^ ((k - 1) * m * D) := by
      have hpow := pow_le_pow_left₀ (by positivity) hB_ge ((k - 1) * m * D)
      rw [mul_pow] at hpow
      have h1 : ((5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ))) ^ ((k - 1) * m * D) =
          (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (m * D) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hexp : (1 / ((k - 1 : ℕ) : ℝ)) * (((k - 1) * m * D : ℕ) : ℝ) = ((m * D : ℕ) : ℝ) := by
          push_cast; field_simp
        rw [hexp, Real.rpow_natCast]
      have h2 : (Real.exp ((N : ℝ) * weilHeight ξ / ((k - 1 : ℕ) : ℝ))) ^ ((k - 1) * m * D) =
          Real.exp ((N : ℝ) * (m : ℝ) * (D : ℝ) * weilHeight ξ) := by
        rw [← Real.exp_natCast_mul]
        congr 1; push_cast; field_simp
      rw [h1, h2] at hpow
      exact hpow
    have hN_split : (k - 1) * m * D + m * D = N := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
      calc (k - 1) * m * D + m * D = ((k - 1) + 1) * m * D := by ring
        _ = k * m * D := by rw [this]
    have hBN : ((∏ w : InfinitePlace K, M w ^ w.mult) ^ m : ℝ) ≤ (B : ℝ) ^ N := by
      calc ((∏ w : InfinitePlace K, M w ^ w.mult) ^ m : ℝ)
          = (∏ w : InfinitePlace K, (M w : ℝ) ^ w.mult) ^ m := by push_cast; rfl
        _ ≤ ((5 * (N + 1 : ℝ) * (N : ℝ) ^ m * (B : ℝ)) ^ D *
              Real.exp ((N : ℝ) * (D : ℝ) * weilHeight ξ)) ^ m :=
            pow_le_pow_left₀ (by positivity) hprod_le m
        _ = (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (m * D) *
              Real.exp ((N : ℝ) * (m : ℝ) * (D : ℝ) * weilHeight ξ) * (B : ℝ) ^ (m * D) := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_natCast_mul]
            rw [mul_comm D m]
            have : (m : ℝ) * ((N : ℝ) * (D : ℝ) * weilHeight ξ) =
                (N : ℝ) * (m : ℝ) * (D : ℝ) * weilHeight ξ := by ring
            rw [this]; ring
        _ ≤ (B : ℝ) ^ ((k - 1) * m * D) * (B : ℝ) ^ (m * D) :=
            mul_le_mul_of_nonneg_right hB_pow (by positivity)
        _ = (B : ℝ) ^ N := by rw [← pow_add, hN_split]
    have hstrict : (B : ℝ) ^ N < (B + 1 : ℝ) ^ (N + 1) := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      calc (B : ℝ) ^ N ≤ (B + 1 : ℝ) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ < (B + 1 : ℝ) ^ N * (B + 1 : ℝ) := by
            have hpos : 0 < (B + 1 : ℝ) ^ N := by positivity
            nlinarith
        _ = (B + 1 : ℝ) ^ (N + 1) := by rw [pow_succ]
    exact lt_of_le_of_lt hBN hstrict
  obtain ⟨c₁, c₂, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  let F : ℤ[X] := ∑ i : Fin (N + 1), C ((c₁ i : ℤ) - (c₂ i : ℤ)) * X ^ i.val
  have hF_coeff : ∀ i : ℕ, F.coeff i =
      if h : i < N + 1 then (c₁ ⟨i, h⟩ : ℤ) - (c₂ ⟨i, h⟩ : ℤ) else 0 := by
    intro i
    change (Polynomial.lcoeff ℤ i) F = _
    simp only [F, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hne; exact ite_eq_right (fun h => hne (Fin.ext h.symm))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun b _ => ite_eq_right (fun (h : i = b.val) => hi (h ▸ b.isLt))
  have hF_ne : F ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hc := hF_coeff i.val
    rw [h0, Polynomial.coeff_zero, dite_eq_left i.isLt] at hc
    have : (c₁ i : ℤ) = (c₂ i : ℤ) := sub_eq_zero.mp hc.symm
    exact Fin.ext (by exact_mod_cast this)
  have hF_deg : F.natDegree ≤ N := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [hF_coeff i, dite_eq_right (by omega)]
  have hF_bound : ∀ i, |(F.coeff i : ℝ)| ≤ (B : ℝ) := by
    intro i
    rw [hF_coeff i]
    split_ifs with hi
    · have h1 : (0 : ℤ) ≤ (c₁ ⟨i, hi⟩ : ℤ) ∧ (c₁ ⟨i, hi⟩ : ℤ) ≤ B :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (c₁ ⟨i, hi⟩).isLt⟩
      have h2 : (0 : ℤ) ≤ (c₂ ⟨i, hi⟩ : ℤ) ∧ (c₂ ⟨i, hi⟩ : ℤ) ≤ B :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (c₂ ⟨i, hi⟩).isLt⟩
      have habs : |(c₁ ⟨i, hi⟩ : ℤ) - (c₂ ⟨i, hi⟩ : ℤ)| ≤ B := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast habs
    · simp
  have hα_zero : ∀ j : Fin m,
      ∑ i : Fin (N + 1), (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
        ((i.val.choose j.val : ℕ) : K) * ξ ^ i.val = 0 := by
    intro j
    let ξ_int : 𝓞 K := ⟨ξ, hξ_int⟩
    let α_int : 𝓞 K := ∑ i : Fin (N + 1), (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : 𝓞 K) *
      ((i.val.choose j.val : ℕ) : 𝓞 K) * ξ_int ^ i.val
    have hα_coe : (α_int : K) = ∑ i : Fin (N + 1), (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
        ((i.val.choose j.val : ℕ) : K) * ξ ^ i.val := by
      change algebraMap (𝓞 K) K α_int = _
      simp only [α_int, map_sum, map_mul, map_pow, map_intCast, map_natCast]
      rfl
    rw [← hα_coe]
    suffices h_lt_one : ∀ w : InfinitePlace K, w (α_int : K) < 1 by
      by_contra hne0
      have hnorm_ne : Algebra.norm ℤ α_int ≠ 0 := by
        intro h0
        have hq : Algebra.norm ℚ (α_int : K) = 0 := by
          rw [← Algebra.coe_norm_int α_int, h0]; simp
        exact hne0 ((Algebra.norm_eq_zero_iff (R := ℚ)).mp hq)
      have hge1 : (1 : ℝ) ≤ |Algebra.norm ℚ (α_int : K)| := by
        rw [← Algebra.coe_norm_int α_int]
        have : (1 : ℤ) ≤ |Algebra.norm ℤ α_int| := Int.one_le_abs hnorm_ne
        exact_mod_cast this
      rw [← InfinitePlace.prod_eq_abs_norm] at hge1
      have hlt1 : ∏ w : InfinitePlace K, w (α_int : K) ^ w.mult < 1 := by
        have hpos_w : ∀ w : InfinitePlace K, 0 < w (α_int : K) ^ w.mult := fun w =>
          pow_pos (InfinitePlace.pos_iff.mpr hne0) _
        have hlt_w : ∀ w : InfinitePlace K, w (α_int : K) ^ w.mult < 1 := fun w =>
          pow_lt_one₀ (apply_nonneg w _) (h_lt_one w) InfinitePlace.mult_pos.ne'
        have hlog_neg : Real.log (∏ w : InfinitePlace K, w (α_int : K) ^ w.mult) < 0 := by
          rw [Real.log_prod (fun w _ => (hpos_w w).ne')]
          exact Finset.sum_neg (fun w _ => Real.log_neg (hpos_w w) (hlt_w w)) Finset.univ_nonempty
        have hexp := Real.exp_lt_exp.mpr hlog_neg
        rw [Real.exp_log (Finset.prod_pos fun w _ => hpos_w w), Real.exp_zero] at hexp
        exact hexp
      linarith
    intro w
    rw [← InfinitePlace.norm_embedding_eq, hα_coe]
    have hdiff : w.embedding (∑ i : Fin (N + 1), (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
        ((i.val.choose j.val : ℕ) : K) * ξ ^ i.val) = z c₁ j w - z c₂ j w := by
      rw [map_sum]
      simp only [z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_mul, map_pow, sub_mul]
    rw [hdiff]
    have hre_le1 : |(z c₁ j w).re| ≤ L w :=
      (Complex.abs_re_le_norm _).trans (hz_norm_le c₁ j w)
    have hre_le2 : |(z c₂ j w).re| ≤ L w :=
      (Complex.abs_re_le_norm _).trans (hz_norm_le c₂ j w)
    have him_le1 : |(z c₁ j w).im| ≤ L w :=
      (Complex.abs_im_le_norm _).trans (hz_norm_le c₁ j w)
    have him_le2 : |(z c₂ j w).im| ≤ L w :=
      (Complex.abs_im_le_norm _).trans (hz_norm_le c₂ j w)
    by_cases hr : w.IsReal
    · have hΦre : bucket w (z c₁ j w).re = bucket w (z c₂ j w).re :=
        congrFun (congrFun (congrArg Prod.fst hΦ) j) ⟨w, hr⟩
      have hre_close : |(z c₁ j w).re - (z c₂ j w).re| ≤ 1 / 2 :=
        hbucket_close w _ _ hre_le1 hre_le2 hΦre
      have him0 : (z c₁ j w - z c₂ j w).im = 0 := by
        rw [← hdiff]
        have hreal := InfinitePlace.isReal_iff.mp hr
        have hconj := ComplexEmbedding.isReal_iff.mp hreal
        have h := congrArg (fun f : K →+* ℂ => f (α_int : K)) hconj
        have him : (star (w.embedding (α_int : K))) = w.embedding (α_int : K) := by
          simpa [ComplexEmbedding.conjugate, hα_coe] using h
        rw [Complex.star_def, Complex.conj_eq_iff_im] at him
        simpa [hα_coe] using him
      have hsq : ‖z c₁ j w - z c₂ j w‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him0]
        simp only [Complex.sub_re, mul_zero, add_zero]
        rw [← sq]
        exact sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hre_close)
      nlinarith [norm_nonneg (z c₁ j w - z c₂ j w)]
    · have hcplx : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hr
      have hΦim : (bucket w (z c₁ j w).re, bucket w (z c₁ j w).im) =
          (bucket w (z c₂ j w).re, bucket w (z c₂ j w).im) :=
        congrFun (congrFun (congrArg Prod.snd hΦ) j) ⟨w, hcplx⟩
      have hre_close : |(z c₁ j w).re - (z c₂ j w).re| ≤ 1 / 2 :=
        hbucket_close w _ _ hre_le1 hre_le2 (congrArg Prod.fst hΦim)
      have him_close : |(z c₁ j w).im - (z c₂ j w).im| ≤ 1 / 2 :=
        hbucket_close w _ _ him_le1 him_le2 (congrArg Prod.snd hΦim)
      have hsq : ‖z c₁ j w - z c₂ j w‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, ← sq]
        exact add_le_add
          (sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hre_close))
          (sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact him_close))
      nlinarith [norm_nonneg (z c₁ j w - z c₂ j w)]
  have hdvd_Q : (minpoly ℚ ξ) ^ m ∣ F.map (Int.castRingHom ℚ) := by
    apply minpoly_pow_dvd_of_iterate_derivative_aeval_zero hξ_int.tower_top
    intro j hj
    have hmul : ξ ^ j * Polynomial.aeval ξ
        (Polynomial.derivative^[j] (F.map (Int.castRingHom ℚ))) = 0 := by
      have hFq : F.map (Int.castRingHom ℚ) =
          ∑ i : Fin (N + 1), C (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : ℚ) * X ^ i.val := by
        simp [F, Polynomial.map_sum]
      rw [hFq, iterate_derivative_finset_sum]
      simp only [Polynomial.iterate_derivative_C_mul, iterate_derivative_X_pow_coeff]
      rw [map_sum, Finset.mul_sum]
      have hfact : ∑ i : Fin (N + 1),
          ξ ^ j * Polynomial.aeval ξ (C (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : ℚ) *
            (C ((Nat.factorial j * i.val.choose j : ℕ) : ℚ) * X ^ (i.val - j))) =
          ((Nat.factorial j : ℕ) : K) *
            ∑ i : Fin (N + 1), (((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
              ((i.val.choose j : ℕ) : K) * ξ ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast,
          Rat.cast_intCast, Rat.cast_natCast, Nat.cast_mul]
        by_cases hji : j ≤ i.val
        · have hpow : ξ ^ j * ξ ^ (i.val - j) = ξ ^ i.val := by
            rw [← pow_add, Nat.add_sub_cancel' hji]
          calc ξ ^ j * ((((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
                (((Nat.factorial j : ℕ) : K) * ((i.val.choose j : ℕ) : K) * ξ ^ (i.val - j)))
              = ((Nat.factorial j : ℕ) : K) * ((((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
                ((i.val.choose j : ℕ) : K)) * (ξ ^ j * ξ ^ (i.val - j)) := by ring
            _ = ((Nat.factorial j : ℕ) : K) * ((((c₁ i : ℤ) - (c₂ i : ℤ) : ℤ) : K) *
                ((i.val.choose j : ℕ) : K) * ξ ^ i.val) := by rw [hpow]; ring
        · have hch0 : i.val.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch0]
      rw [hfact, hα_zero ⟨j, hj⟩, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero j hξ0)
  have hdvd_Z : (minpoly ℤ ξ) ^ m ∣ F := by
    have hmon : ((minpoly ℤ ξ) ^ m).Monic := (minpoly.monic hξ_int).pow m
    have hmod_eq : F = (minpoly ℤ ξ) ^ m * (F /ₘ (minpoly ℤ ξ) ^ m) +
        (F %ₘ (minpoly ℤ ξ) ^ m) :=
      (Polynomial.modByMonic_add_div F ((minpoly ℤ ξ) ^ m)).symm.trans (add_comm _ _)
    have hR0 : F %ₘ (minpoly ℤ ξ) ^ m = 0 := by
      have hmap_R : (F %ₘ (minpoly ℤ ξ) ^ m).map (Int.castRingHom ℚ) = 0 := by
        rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hmon, Polynomial.map_pow]
        have hminQ : (minpoly ℤ ξ).map (Int.castRingHom ℚ) = minpoly ℚ ξ :=
          (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hξ_int).symm
        rw [hminQ]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd ((minpoly.monic hξ_int.tower_top).pow m)).mpr
          hdvd_Q
      exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap_R)
    refine ⟨F /ₘ (minpoly ℤ ξ) ^ m, ?_⟩
    rw [hR0, add_zero] at hmod_eq
    exact hmod_eq
  exact ⟨F, hF_ne, hF_deg, hF_bound, hdvd_Z⟩

end AuxiliaryPolynomial

section FreshmanAndPrimes

/-- Freshman's Dream for integer polynomials: for any prime `p` and `f : ℤ[X]`,
`f(X^p) ≡ f(X)^p (mod p)` in `ℤ[X]`. -/
lemma poly_comp_X_pow_sub_pow_dvd (p : ℕ) [hp : Fact p.Prime] (f : ℤ[X]) :
    ∃ H : ℤ[X], f.comp (X ^ p) = f ^ p + C (p : ℤ) * H := by
  have hmod : (f.comp (X ^ p) - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_X]
    have hkey : ∀ g : (ZMod p)[X], g.comp (X ^ p) = g ^ p := by
      intro g
      induction g using Polynomial.induction_on' with
      | add a b iha ihb =>
        rw [Polynomial.add_comp, iha, ihb, add_pow_char]
      | monomial n a =>
        rw [Polynomial.monomial_comp, Polynomial.monomial_pow, ZMod.pow_card,
          ← pow_mul, mul_comm p n, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [hkey, sub_self]
  have hdvd_coeff : ∀ i, (p : ℤ) ∣ (f.comp (X ^ p) - f ^ p).coeff i := by
    intro i
    have hi := congrArg (fun g => g.coeff i) hmod
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
  let H : ℤ[X] := ∑ i ∈ (f.comp (X ^ p) - f ^ p).support,
    C (((f.comp (X ^ p) - f ^ p).coeff i) / (p : ℤ)) * X ^ i
  refine ⟨H, ?_⟩
  have hsub : f.comp (X ^ p) - f ^ p = C (p : ℤ) * H := by
    ext i
    rw [Polynomial.coeff_C_mul]
    have hHi : H.coeff i = ∑ j ∈ (f.comp (X ^ p) - f ^ p).support,
        if i = j then (f.comp (X ^ p) - f ^ p).coeff j / (p : ℤ) else 0 := by
      change (Polynomial.lcoeff ℤ i) H = _
      simp only [H, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [hHi]
    by_cases hi : i ∈ (f.comp (X ^ p) - f ^ p).support
    · rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        exact (Int.mul_ediv_cancel' (hdvd_coeff i)).symm
      · intro j _ hne; exact ite_eq_right (fun (h : i = j) => hne h.symm)
      · intro h; exact (h hi).elim
    · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (fun (h : i = j) => hi (h ▸ hj))), mul_zero]
      exact Polynomial.notMem_support_iff.mp hi
  rw [← hsub]
  ring

/-- Norm bound from `f^m ∣ F` at a prime `p` with `F(ξ^p) ≠ 0`. -/
lemma prime_pow_le_of_eval_ne_zero {K : Type*} [Field K] [NumberField K]
    {ξ : K} (hξ_int : IsIntegral ℤ ξ)
    {F : ℤ[X]} {N m p : ℕ} {B : ℝ} (hp : p.Prime)
    (hF_deg : F.natDegree ≤ N) (hF_bound : ∀ i, |(F.coeff i : ℝ)| ≤ B) (hB0 : 0 ≤ B)
    (hdvd : (minpoly ℤ ξ) ^ m ∣ F) (hne : Polynomial.aeval (ξ ^ p) F ≠ 0) :
    (p : ℝ) ^ m ≤ ((N + 1 : ℝ) * B) * Real.exp ((p : ℝ) * (N : ℝ) * weilHeight ξ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G, hFG⟩ := hdvd
  obtain ⟨H, hH⟩ := poly_comp_X_pow_sub_pow_dvd p (minpoly ℤ ξ)
  let ξ_int : 𝓞 K := ⟨ξ, hξ_int⟩
  have hmin0 : Polynomial.aeval ξ_int (minpoly ℤ ξ) = 0 := by
    apply Subtype.ext
    change (IsScalarTower.toAlgHom ℤ (𝓞 K) K) (Polynomial.aeval ξ_int (minpoly ℤ ξ)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval ℤ ξ
  have hf_p : Polynomial.aeval (ξ_int ^ p) (minpoly ℤ ξ) =
      (p : 𝓞 K) * Polynomial.aeval ξ_int H := by
    have h1 : Polynomial.aeval (ξ_int ^ p) (minpoly ℤ ξ) =
        Polynomial.aeval ξ_int ((minpoly ℤ ξ).comp (X ^ p)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    rw [h1, hH, map_add, map_pow, map_mul, Polynomial.aeval_C, hmin0]
    have h0p : (0 : 𝓞 K) ^ p = 0 := zero_pow hp.ne_zero
    rw [h0p, zero_add]
    simp
  have hF_p : Polynomial.aeval (ξ_int ^ p) F =
      (p : 𝓞 K) ^ m * ((Polynomial.aeval ξ_int H) ^ m * Polynomial.aeval (ξ_int ^ p) G) := by
    rw [hFG, map_mul, map_pow, hf_p, mul_pow, mul_assoc]
  have hnorm_dvd : ((p : ℤ) ^ m) ^ Module.finrank ℚ K ∣
      Algebra.norm ℤ (Polynomial.aeval (ξ_int ^ p) F) := by
    rw [hF_p, map_mul]
    refine dvd_mul_of_dvd_left ?_ _
    have hnorm_p : Algebra.norm ℤ ((p : 𝓞 K) ^ m) = ((p : ℤ) ^ m) ^ Module.finrank ℚ K := by
      have : (p : 𝓞 K) ^ m = algebraMap ℤ (𝓞 K) ((p : ℤ) ^ m) := by simp
      rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K]
    rw [hnorm_p]
  have hnorm_ge : ((p : ℝ) ^ m) ^ Module.finrank ℚ K ≤
      |Algebra.norm ℚ (Polynomial.aeval (ξ ^ p) F)| := by
    have hval_coe : ((Polynomial.aeval (ξ_int ^ p) F : 𝓞 K) : K) =
        Polynomial.aeval (ξ ^ p) F := by
      change (IsScalarTower.toAlgHom ℤ (𝓞 K) K) (Polynomial.aeval (ξ_int ^ p) F) = _
      rw [← Polynomial.aeval_algHom_apply]
      rw [map_pow]
      rfl
    have hnorm_ne : Algebra.norm ℤ (Polynomial.aeval (ξ_int ^ p) F) ≠ 0 := by
      intro h0
      have hq : Algebra.norm ℚ (Polynomial.aeval (ξ ^ p) F) = 0 := by
        rw [← hval_coe, ← Algebra.coe_norm_int, h0]; simp
      exact hne ((Algebra.norm_eq_zero_iff (R := ℚ)).mp hq)
    rw [← hval_coe, ← Algebra.coe_norm_int]
    have hdvd_abs : ((p : ℤ) ^ m) ^ Module.finrank ℚ K ∣
        |Algebra.norm ℤ (Polynomial.aeval (ξ_int ^ p) F)| := by
      rcases abs_cases (Algebra.norm ℤ (Polynomial.aeval (ξ_int ^ p) F)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact hnorm_dvd
      · rw [h1]; exact dvd_neg.mpr hnorm_dvd
    have hle : ((p : ℤ) ^ m) ^ Module.finrank ℚ K ≤
        |Algebra.norm ℤ (Polynomial.aeval (ξ_int ^ p) F)| :=
      Int.le_of_dvd (abs_pos.mpr hnorm_ne) hdvd_abs
    exact_mod_cast hle
  have hinf_ub : ∀ w : InfinitePlace K,
      w (Polynomial.aeval (ξ ^ p) F) ≤ ((N + 1 : ℝ) * B) * (max 1 (w ξ)) ^ (p * N) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq]
    have heval : w.embedding (Polynomial.aeval (ξ ^ p) F) =
        ∑ i ∈ Finset.range (N + 1), (F.coeff i : ℂ) * (w.embedding ξ) ^ (p * i) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hF_deg), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_mul, map_pow, ← pow_mul]
    rw [heval]
    calc ‖∑ i ∈ Finset.range (N + 1), (F.coeff i : ℂ) * (w.embedding ξ) ^ (p * i)‖
        ≤ ∑ i ∈ Finset.range (N + 1), ‖(F.coeff i : ℂ) * (w.embedding ξ) ^ (p * i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (N + 1), B * (max 1 (w ξ)) ^ (p * N) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast, InfinitePlace.norm_embedding_eq]
          have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hw_le : (w ξ) ^ (p * i) ≤ (max 1 (w ξ)) ^ (p * N) := by
            calc (w ξ) ^ (p * i) ≤ (max 1 (w ξ)) ^ (p * i) :=
                  pow_le_pow_left₀ (apply_nonneg w ξ) (le_max_right 1 _) _
              _ ≤ (max 1 (w ξ)) ^ (p * N) :=
                  pow_le_pow_right₀ (le_max_left 1 _) (Nat.mul_le_mul_left p hi_le)
          exact mul_le_mul (hF_bound i) hw_le (pow_nonneg (apply_nonneg w ξ) _) hB0
      _ = ((N + 1 : ℝ) * B) * (max 1 (w ξ)) ^ (p * N) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hprod_ub : |Algebra.norm ℚ (Polynomial.aeval (ξ ^ p) F)| ≤
      (((N + 1 : ℝ) * B) * Real.exp ((p : ℝ) * (N : ℝ) * weilHeight ξ)) ^ Module.finrank ℚ K := by
    rw [← InfinitePlace.prod_eq_abs_norm]
    calc ∏ w : InfinitePlace K, w (Polynomial.aeval (ξ ^ p) F) ^ w.mult
        ≤ ∏ w : InfinitePlace K, (((N + 1 : ℝ) * B) * (max 1 (w ξ)) ^ (p * N)) ^ w.mult := by
          gcongr with w
          exact hinf_ub w
      _ = (∏ w : InfinitePlace K, ((N + 1 : ℝ) * B) ^ w.mult) *
            (∏ w : InfinitePlace K, (max 1 (w ξ)) ^ w.mult) ^ (p * N) := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow, ← pow_mul, mul_comm (p * N) w.mult, pow_mul]
      _ = ((N + 1 : ℝ) * B) ^ Module.finrank ℚ K *
            (Real.exp ((Module.finrank ℚ K : ℝ) * weilHeight ξ)) ^ (p * N) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
            prod_max_one_eq_exp_of_isIntegral hξ_int]
      _ = (((N + 1 : ℝ) * B) * Real.exp ((p : ℝ) * (N : ℝ) * weilHeight ξ)) ^
            Module.finrank ℚ K := by
          conv_rhs => rw [mul_pow, ← Real.exp_natCast_mul]
          conv_lhs => rw [← Real.exp_natCast_mul]
          congr 2; push_cast; ring
  have hcomb := hnorm_ge.trans hprod_ub
  have hD_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact le_of_pow_le_pow_left₀ hD_pos.ne' (by positivity) hcomb

/-- Using Bertrand's postulate, construct `L` strictly increasing primes in `(P₀, 2^L * P₀]`. -/
lemma exists_primes_in_range (P₀ L : ℕ) (hP₀ : 1 ≤ P₀) :
    ∃ p : Fin L → ℕ, StrictMono p ∧ (∀ t, (p t).Prime) ∧
      (∀ t, P₀ < p t ∧ p t ≤ 2 ^ L * P₀) := by
  induction L with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ L ih =>
    obtain ⟨p, hmono, hpr, hrng⟩ := ih
    let prev := if h : L = 0 then P₀ else p ⟨L - 1, by omega⟩
    have hprev_pos : prev ≠ 0 := by
      dsimp only [prev]; split_ifs with h
      · omega
      · exact (hpr ⟨L - 1, by omega⟩).ne_zero
    obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul prev hprev_pos
    let p' : Fin (L + 1) → ℕ := fun t =>
      if h : t.val < L then p ⟨t.val, h⟩ else q
    have hq_gt_all : ∀ t : Fin L, p t < q := by
      intro t
      have ht_lt : t.val < L := t.isLt
      have hL0 : L ≠ 0 := by omega
      have hle : p t ≤ p ⟨L - 1, by omega⟩ := hmono.monotone (by show t.val ≤ L - 1; omega)
      have hprev_eq : prev = p ⟨L - 1, by omega⟩ := dite_eq_right hL0
      omega
    have hq_gt_P0 : P₀ < q := by
      by_cases hL0 : L = 0
      · simpa [prev, hL0] using hq_gt
      · exact lt_trans (hrng ⟨L - 1, by omega⟩).1 (hq_gt_all ⟨L - 1, by omega⟩)
    have hq_le_pow : q ≤ 2 ^ (L + 1) * P₀ := by
      by_cases hL0 : L = 0
      · subst hL0; simpa [prev] using hq_le
      · have hprev_eq : prev = p ⟨L - 1, by omega⟩ := dite_eq_right hL0
        rw [hprev_eq] at hq_le
        have h1 := (hrng ⟨L - 1, by omega⟩).2
        calc q ≤ 2 * p ⟨L - 1, by omega⟩ := hq_le
          _ ≤ 2 * (2 ^ L * P₀) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (L + 1) * P₀ := by rw [pow_succ', mul_assoc]
    refine ⟨p', ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [p']
      by_cases hb : b.val < L
      · have ha : a.val < L := lt_trans hab hb
        rw [dite_eq_left ha, dite_eq_left hb]
        exact hmono (by exact hab)
      · have ha : a.val < L := by omega
        rw [dite_eq_left ha, dite_eq_right hb]
        exact hq_gt_all ⟨a.val, ha⟩
    · intro t
      dsimp only [p']
      split_ifs with ht
      · exact hpr ⟨t.val, ht⟩
      · exact hq_pr
    · intro t
      dsimp only [p']
      split_ifs with ht
      · exact ⟨(hrng ⟨t.val, ht⟩).1,
          (hrng ⟨t.val, ht⟩).2.trans (Nat.mul_le_mul_right P₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)))⟩
      · exact ⟨hq_gt_P0, hq_le_pow⟩

end FreshmanAndPrimes

section DobrowolskiMain

/-- Reduction step when `deg(ξ^p) < deg(ξ)`: either `d = p` (power height drops by `p` while
degree drops by `p`, gaining `p^ε > 1`), or `1 < d < p` (`gcd(d, p) = 1` gives `β ∈ ℚ(ξ^p)`
with `β^p = ξ^p`, hence `weilHeight β = weilHeight ξ` and strictly smaller degree). -/
private lemma dobrowolski_degree_drop {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {K : Type} [Field K] [NumberField K] {ξ : K}
    (hξ_int : IsIntegral ℤ ξ) (hξ0 : ξ ≠ 0) (hnot : ¬ IsOfFinOrder ξ)
    (hK_eq : Module.finrank ℚ K = (minpoly ℚ ξ).natDegree)
    {p : ℕ} (hp : p.Prime)
    (hdrop : (minpoly ℚ (ξ ^ p)).natDegree < (minpoly ℚ ξ).natDegree)
    (ih : ∀ D' < (minpoly ℚ ξ).natDegree,
      ∀ (L : Type) [Field L] [NumberField L] (η : L),
        IsIntegral ℤ η → η ≠ 0 → ¬ IsOfFinOrder η →
        (minpoly ℚ η).natDegree = D' →
        c * (D' : ℝ) ^ (-(1 + ε)) ≤ weilHeight η) :
    c * ((minpoly ℚ ξ).natDegree : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ := by
  let D := (minpoly ℚ ξ).natDegree
  let D' := (minpoly ℚ (ξ ^ p)).natDegree
  let K' : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({ξ ^ p} : Set K)
  have : NumberField K' := NumberField.mk
  have hD'_eq : Module.finrank ℚ K' = D' :=
    IntermediateField.adjoin.finrank (hξ_int.pow p).tower_top
  let d := Module.finrank K' K
  have hmul : D' * d = D := by
    rw [← hD'_eq]
    dsimp only [D, d]
    rw [← hK_eq]
    exact Module.finrank_mul_finrank ℚ K' K
  have hξp_ne : ξ ^ p ≠ 0 := pow_ne_zero p hξ0
  have hξp_not : ¬ IsOfFinOrder (ξ ^ p) := fun h => by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    rw [← pow_mul] at hpow
    exact hnot (isOfFinOrder_iff_pow_eq_one.mpr ⟨p * n, Nat.mul_pos hp.pos hn, hpow⟩)
  have hd_le_p : d ≤ p := by
    have hK_top : IntermediateField.adjoin K' ({ξ} : Set K) = ⊤ := by
      have hQ_top : IntermediateField.adjoin ℚ ({ξ} : Set K) = ⊤ := by
        have hsub : (IntermediateField.adjoin ℚ ({ξ} : Set K)).toSubmodule = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          change Module.finrank ℚ (IntermediateField.adjoin ℚ ({ξ} : Set K)) = Module.finrank ℚ K
          rw [IntermediateField.adjoin.finrank hξ_int.tower_top, hK_eq]
        ext y
        simp only [IntermediateField.mem_top, iff_true]
        have : y ∈ (IntermediateField.adjoin ℚ ({ξ} : Set K)).toSubmodule := by rw [hsub]; trivial
        exact this
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ IntermediateField.adjoin ℚ ({ξ} : Set K) := by rw [hQ_top]; trivial
      -- adjoin ℚ {ξ} ⊆ adjoin K' {ξ} as subfields of K
      let E : IntermediateField ℚ K :=
        (IntermediateField.adjoin K' ({ξ} : Set K)).restrictScalars ℚ
      have hle : IntermediateField.adjoin ℚ ({ξ} : Set K) ≤ E :=
        IntermediateField.adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K' ξ))
      exact hle hy
    have hd_eq : d = (minpoly K' ξ).natDegree := by
      have h1 := IntermediateField.adjoin.finrank
        (IsIntegral.tower_top (R := ℚ) (A := K') hξ_int.tower_top)
      rw [hK_top] at h1
      have htop : Module.finrank K' (⊤ : IntermediateField K' K) = Module.finrank K' K :=
        LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
      rw [htop] at h1
      exact h1
    rw [hd_eq]
    let g : K'[X] := X ^ p - C ⟨ξ ^ p, IntermediateField.mem_adjoin_simple_self ℚ (ξ ^ p)⟩
    have hg_ne : g ≠ 0 := by
      intro h0
      have := congrArg (fun f => f.coeff p) h0
      simp [g, Polynomial.coeff_X_pow, Polynomial.coeff_C, hp.ne_zero] at this
    have hg_eval : Polynomial.aeval ξ g = 0 := by
      simp [g, IntermediateField.algebraMap_apply]
    have hdvd : minpoly K' ξ ∣ g := minpoly.dvd K' ξ hg_eval
    have hdeg_g : g.natDegree ≤ p :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le p) (by simp))
    exact (Polynomial.natDegree_le_of_dvd hdvd hg_ne).trans hdeg_g
  have hD'_pos : 0 < D' := by rw [← hD'_eq]; exact Module.finrank_pos
  have hd_gt_one : 1 < d := by nlinarith
  by_cases hdp : d = p
  · have hih := ih D' hdrop K (ξ ^ p) (hξ_int.pow p) hξp_ne hξp_not rfl
    rw [weilHeight_pow] at hih
    have hD_eq : (D : ℝ) = (D' : ℝ) * (p : ℝ) := by exact_mod_cast hmul.symm.trans (by rw [hdp])
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hD'_posR : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast hD'_pos
    have h1 : (p : ℝ) ^ (1 + ε) * (D : ℝ) ^ (-(1 + ε)) = (D' : ℝ) ^ (-(1 + ε)) := by
      rw [hD_eq, Real.mul_rpow hD'_posR.le hp_pos.le, ← mul_assoc, mul_comm ((p : ℝ) ^ (1 + ε)),
        mul_assoc, ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hp_eps : (1 : ℝ) ≤ (p : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) hε.le
    have hmul_p : (p : ℝ) * (c * (D : ℝ) ^ (-(1 + ε))) ≤ (p : ℝ) * weilHeight ξ := by
      calc (p : ℝ) * (c * (D : ℝ) ^ (-(1 + ε)))
          ≤ (p : ℝ) * (p : ℝ) ^ ε * (c * (D : ℝ) ^ (-(1 + ε))) := by
            have : 0 ≤ (p : ℝ) * (c * (D : ℝ) ^ (-(1 + ε))) := by positivity
            nlinarith
        _ = c * ((p : ℝ) ^ (1 + ε) * (D : ℝ) ^ (-(1 + ε))) := by
            rw [Real.rpow_add hp_pos, Real.rpow_one]; ring
        _ = c * (D' : ℝ) ^ (-(1 + ε)) := by rw [h1]
        _ ≤ (p : ℝ) * weilHeight ξ := hih
    exact le_of_mul_le_mul_left hmul_p hp_pos
  · have hd_lt_p : d < p := lt_of_le_of_ne hd_le_p hdp
    have hcop : Nat.Coprime d p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd_lt_p)).symm
    let γ : K' := Algebra.norm K' ξ
    let ξp' : K' := ⟨ξ ^ p, IntermediateField.mem_adjoin_simple_self ℚ (ξ ^ p)⟩
    have hγ_pow : γ ^ p = ξp' ^ d := by
      obtain ⟨φ⟩ := (inferInstance : Nonempty (K' →+* ℂ))
      apply φ.injective
      let : Algebra K' ℂ := φ.toAlgebra
      have hfin : Module.Finite K' K := Module.Finite.of_restrictScalars_finite ℚ K' K
      have hsep : Algebra.IsSeparable K' K := inferInstance
      have hnorm_prod : φ γ = ∏ σ : K →ₐ[K'] ℂ, σ ξ :=
        Algebra.norm_eq_prod_embeddings K' ℂ ξ
      rw [map_pow, hnorm_prod, ← Finset.prod_pow]
      have hterm : ∀ σ : K →ₐ[K'] ℂ, (σ ξ) ^ p = φ ξp' := fun σ => by
        rw [← map_pow]
        have : ξ ^ p = algebraMap K' K ξp' := rfl
        rw [this, σ.commutes]
        rfl
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, AlgHom.card K' K ℂ, map_pow]
      rfl
    have hξp'_ne : ξp' ≠ 0 := fun h => hξp_ne (congrArg Subtype.val h)
    let a : ℤ := Nat.gcdA d p
    let b : ℤ := Nat.gcdB d p
    have hbez : (d : ℤ) * a + (p : ℤ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one] at h
      push_cast at h
      linarith
    let β : K' := γ ^ a * ξp' ^ b
    have hβ_pow : β ^ p = ξp' := by
      have h1 : β ^ (p : ℤ) = ξp' := by
        simp only [β, mul_zpow, ← zpow_mul]
        have hγz : γ ^ (p : ℤ) = ξp' ^ (d : ℤ) := by exact_mod_cast hγ_pow
        have hγa : γ ^ (a * (p : ℤ)) = ξp' ^ ((d : ℤ) * a) := by
          rw [mul_comm a (p : ℤ), zpow_mul, hγz, ← zpow_mul]
        rw [hγa, ← zpow_add₀ hξp'_ne, mul_comm b (p : ℤ), hbez, zpow_one]
      exact_mod_cast h1
    have hξp'_int : IsIntegral ℤ ξp' :=
      isIntegral_int_of_injective K'.val.toRingHom K'.val.injective (hξ_int.pow p)
    have hβ_int : IsIntegral ℤ β := by
      have hpow_int : IsIntegral ℤ (β ^ p) := hβ_pow ▸ hξp'_int
      obtain ⟨P, hP_mon, hP_eval⟩ := hpow_int
      refine ⟨P.comp (X ^ p), ?_, ?_⟩
      · exact hP_mon.comp (Polynomial.monic_X_pow p) (by simp [hp.ne_zero])
      · rw [← Polynomial.aeval_def, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
        exact hP_eval
    have hβ_ne : β ≠ 0 := fun h => hξp'_ne (by rw [← hβ_pow, h, zero_pow hp.ne_zero])
    have hβ_not : ¬ IsOfFinOrder β := fun h => by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
      have : ξp' ^ n = 1 := by rw [← hβ_pow, ← pow_mul, mul_comm p n, pow_mul, hpow, one_pow]
      exact hξp_not (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val this⟩)
    have hβ_height : weilHeight β = weilHeight ξ := by
      have h1 : (p : ℝ) * weilHeight β = weilHeight ξp' := by
        rw [← weilHeight_pow, hβ_pow]
      have h2 : weilHeight ξp' = weilHeight (ξ ^ p) :=
        (weilHeight_map_of_isIntegral K'.val.toRingHom hξp'_int).symm
      rw [h2, weilHeight_pow] at h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      exact mul_left_cancel₀ hp_pos.ne' h1
    have hdegβ_le : (minpoly ℚ β).natDegree ≤ D' := by
      rw [← hD'_eq, ← IntermediateField.adjoin.finrank hβ_int.tower_top]
      exact finrank_intermediateField_le _
    have hdegβ_lt : (minpoly ℚ β).natDegree < D := lt_of_le_of_lt hdegβ_le hdrop
    have hih := ih (minpoly ℚ β).natDegree hdegβ_lt K' β hβ_int hβ_ne hβ_not rfl
    rw [hβ_height] at hih
    have hdegβ_pos : (0 : ℝ) < ((minpoly ℚ β).natDegree : ℝ) := by
      rw [← IntermediateField.adjoin.finrank hβ_int.tower_top]
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := IntermediateField.adjoin ℚ ({β} : Set K')))
    have hmono : (D : ℝ) ^ (-(1 + ε)) ≤ ((minpoly ℚ β).natDegree : ℝ) ^ (-(1 + ε)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hdegβ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hdegβ_pos _)
        (Real.rpow_le_rpow hdegβ_pos.le (by exact_mod_cast hdegβ_lt.le) (by linarith))
    exact (mul_le_mul_of_nonneg_left hmono hc.le).trans hih

set_option maxHeartbeats 2000000 in
/-- **Dobrowolski's Lower Bound (polynomial exponent version)**:
For every `ε > 0`, there exists `c > 0` such that for every number field `K` and every
nonzero non-root-of-unity `ξ : K`,
`c * (Module.finrank ℚ K : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ`. -/
theorem dobrowolski_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ (K : Type) [Field K] [NumberField K] (ξ : K),
      ξ ≠ 0 → ¬ IsOfFinOrder ξ →
      c * (Module.finrank ℚ K : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ := by
  let m : ℕ := max 1 (Nat.ceil (3 / ε))
  have hm : 1 ≤ m := le_max_left 1 _
  have hm_eps : (3 : ℝ) ≤ (m : ℝ) * ε := by
    have h1 : 3 / ε ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    exact (div_le_iff₀ hε).mp h1
  let k : ℕ := m + 3
  have hk : 2 ≤ k := by omega
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  let L : ℕ := k * m + 1
  let A_poly : ℝ := 2 * (2 * (k * m : ℝ)) *
    (5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ))
  have hApoly_pos : 0 < A_poly := by
    have hkm_pos : (0 : ℝ) < (k * m : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) hm)
    positivity
  let C_exp : ℝ := (k * m : ℝ) / ((k - 1 : ℕ) : ℝ) + (2 ^ (L + 1) : ℝ) * (k * m : ℝ)
  have hCexp_pos : 0 < C_exp := by
    have hkm_pos : (0 : ℝ) < (k * m : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) hm)
    positivity
  let D₀ : ℕ := max 2 (Nat.ceil (2 * A_poly))
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := dobrowolski_small_degree D₀
  let c : ℝ := min (min (Real.log 2) c₀) (Real.log 2 / C_exp)
  have hc_pos : 0 < c := by
    refine lt_min (lt_min (Real.log_pos one_lt_two) hc₀_pos)
      (div_pos (Real.log_pos one_lt_two) hCexp_pos)
  have hc_le_log2 : c ≤ Real.log 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_c0 : c ≤ c₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_main : c ≤ Real.log 2 / C_exp := min_le_right _ _
  have hmain : ∀ D : ℕ, ∀ (K : Type) [Field K] [NumberField K] (ξ : K),
      IsIntegral ℤ ξ → ξ ≠ 0 → ¬ IsOfFinOrder ξ →
      (minpoly ℚ ξ).natDegree = D →
      c * (D : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      -- Step 1: prove for a primitive field `K₀` with `finrank ℚ K₀ = D`
      have hprim : ∀ (K₀ : Type) [Field K₀] [NumberField K₀] (ξ₀ : K₀),
          IsIntegral ℤ ξ₀ → ξ₀ ≠ 0 → ¬ IsOfFinOrder ξ₀ →
          (minpoly ℚ ξ₀).natDegree = D → Module.finrank ℚ K₀ = D →
          c * (D : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ₀ := by
        intro K₀ _ _ ξ₀ hξ₀_int hξ₀_ne hξ₀_not hdeg₀ hK₀_rank
        have hD_pos : 1 ≤ D := by rw [← hK₀_rank]; exact Module.finrank_pos
        by_cases hsmall : D ≤ D₀
        · have h1 := hc₀_bound K₀ ξ₀ hξ₀_int hξ₀_ne hξ₀_not (by rw [hdeg₀]; exact hsmall)
          have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
          have hrpow_le1 : (D : ℝ) ^ (-(1 + ε)) ≤ 1 := by
            rw [Real.rpow_neg (by linarith)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hD_ge1 (by linarith))
          calc c * (D : ℝ) ^ (-(1 + ε)) ≤ c₀ * 1 :=
                mul_le_mul hc_le_c0 hrpow_le1 (by positivity) hc₀_pos.le
            _ = c₀ := mul_one c₀
            _ ≤ weilHeight ξ₀ := h1
        push Not at hsmall
        have hD_gt_D0 : D₀ < D := hsmall
        let P₀ : ℕ := Nat.ceil ((D : ℝ) ^ ε)
        have hP₀_pos : 1 ≤ P₀ := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hD_pos) _)).ne'
        obtain ⟨p, hp_mono, hp_prime, hp_rng⟩ := exists_primes_in_range P₀ L hP₀_pos
        by_cases hdrop_ex : ∃ t : Fin L, (minpoly ℚ (ξ₀ ^ p t)).natDegree < D
        · obtain ⟨t, ht⟩ := hdrop_ex
          rw [← hdeg₀]
          exact dobrowolski_degree_drop hε hc_pos hξ₀_int hξ₀_ne hξ₀_not
            (by rw [hK₀_rank, hdeg₀]) (hp_prime t) (by rw [hdeg₀]; exact ht)
            (fun D' hD' => ih D' (by rw [← hdeg₀]; exact hD'))
        push Not at hdrop_ex
        have hdeg_p : ∀ t : Fin L, (minpoly ℚ (ξ₀ ^ p t)).natDegree = D := fun t => by
          refine le_antisymm ?_ (hdrop_ex t)
          rw [← hK₀_rank, ← IntermediateField.adjoin.finrank (hξ₀_int.pow (p t)).tower_top]
          exact finrank_intermediateField_le _
        let N := k * m * D
        let B := Nat.ceil ((5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          Real.exp ((N : ℝ) * weilHeight ξ₀ / ((k - 1 : ℕ) : ℝ)))
        obtain ⟨F, hF_ne, hF_deg, hF_bound, hF_dvd⟩ :=
          exists_auxiliary_poly_dobrowolski hξ₀_int hξ₀_ne hm hk
        rw [hK₀_rank] at hF_deg hF_bound
        have hex_ne : ∃ t : Fin L, Polynomial.aeval (ξ₀ ^ p t) F ≠ 0 := by
          by_contra hall
          push Not at hall
          let g : Fin L → ℚ[X] := fun t => minpoly ℚ (ξ₀ ^ p t)
          have hg_irr : ∀ t, Irreducible (g t) := fun t =>
            minpoly.irreducible (hξ₀_int.pow (p t)).tower_top
          have hg_mon : ∀ t, (g t).Monic := fun t =>
            minpoly.monic (hξ₀_int.pow (p t)).tower_top
          have hg_inj : Function.Injective g := by
            intro t₁ t₂ heq
            have hh := weilHeight_eq_of_minpoly_eq (hξ₀_int.pow (p t₁)) (hξ₀_int.pow (p t₂)) heq
            rw [weilHeight_pow, weilHeight_pow] at hh
            have hpos := weilHeight_pos_of_not_isOfFinOrder hξ₀_ne hξ₀_not
            have hp_eq : (p t₁ : ℝ) = (p t₂ : ℝ) := mul_right_cancel₀ hpos.ne' hh
            exact hp_mono.injective (by exact_mod_cast hp_eq)
          have hg_cop : Pairwise (fun t₁ t₂ => IsCoprime (g t₁) (g t₂)) := by
            intro t₁ t₂ hne
            have hdvd_not : ¬ (g t₁ ∣ g t₂) := by
              intro hdvd
              have hassoc := (hg_irr t₁).associated_of_dvd (hg_irr t₂) hdvd
              exact hne (hg_inj (Polynomial.eq_of_monic_of_associated (hg_mon t₁) (hg_mon t₂) hassoc))
            exact (hg_irr t₁).coprime_iff_not_dvd.mpr hdvd_not
          have hdvd_all : ∀ t, g t ∣ F.map (Int.castRingHom ℚ) := fun t => by
            apply minpoly.dvd ℚ (ξ₀ ^ p t)
            rw [← Polynomial.aeval_eq_aeval_map (φ := Int.castRingHom ℚ)
              (RingHom.ext_int _ _) F (ξ₀ ^ p t)]
            exact hall t
          have hprod_dvd : (∏ t : Fin L, g t) ∣ F.map (Int.castRingHom ℚ) :=
            Finset.prod_dvd_of_coprime (fun t₁ _ t₂ _ hne => hg_cop hne) (fun t _ => hdvd_all t)
          have hFq_ne : F.map (Int.castRingHom ℚ) ≠ 0 := by
            intro h0
            exact hF_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
              (by simpa using h0))
          have hdeg_prod : (∏ t : Fin L, g t).natDegree = L * D := by
            rw [Polynomial.natDegree_prod _ _ (fun t _ => (hg_mon t).ne_zero)]
            simp [g, hdeg_p]
          have hdeg_le : L * D ≤ N := by
            rw [← hdeg_prod]
            exact (Polynomial.natDegree_le_of_dvd hprod_dvd hFq_ne).trans
              (Polynomial.natDegree_map_le.trans hF_deg)
          have : L * D = N + D := by simp only [L, N]; ring
          omega
        obtain ⟨t, ht_ne⟩ := hex_ne
        have hnorm := prime_pow_le_of_eval_ne_zero hξ₀_int (hp_prime t) hF_deg hF_bound
          (Nat.cast_nonneg B) hF_dvd ht_ne
        have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have hD_ge1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
        have hN_eqR : (N : ℝ) = (k * m : ℝ) * (D : ℝ) := by push_cast [N]; ring
        have hN1_le : (N + 1 : ℝ) ≤ 2 * (k * m : ℝ) * (D : ℝ) := by
          have : (1 : ℝ) ≤ (k * m : ℝ) * (D : ℝ) := by
            have : 1 ≤ k * m * D := by
              simpa using Nat.mul_le_mul (Nat.mul_le_mul (one_le_two.trans hk) hm) hD_pos
            exact_mod_cast this
          linarith
        let X_val : ℝ := (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          Real.exp ((N : ℝ) * weilHeight ξ₀ / ((k - 1 : ℕ) : ℝ))
        have hX_ge1 : 1 ≤ X_val := by
          have h1 : 1 ≤ (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
            apply Real.one_le_rpow _ (by positivity)
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
              have : 1 ≤ k * m * D := by
                simpa using Nat.mul_le_mul (Nat.mul_le_mul (one_le_two.trans hk) hm) hD_pos
              exact_mod_cast this
            have hNm : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
            nlinarith
          have h2 : 1 ≤ Real.exp ((N : ℝ) * weilHeight ξ₀ / ((k - 1 : ℕ) : ℝ)) :=
            Real.one_le_exp (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (weilHeight_nonneg _)) hkm1_pos.le)
          exact one_le_mul_of_one_le_of_one_le h1 h2
        have hB_le : (B : ℝ) ≤ 2 * X_val := by
          have hlt : (B : ℝ) < X_val + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
        have hpoly_le : (N + 1 : ℝ) * (2 * (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ))) ≤
            A_poly * (D : ℝ) ^ (2 : ℕ) := by
          have h5_le : 5 * (N + 1 : ℝ) * (N : ℝ) ^ m ≤
              (5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) * (D : ℝ) ^ (m + 1) := by
            rw [hN_eqR, mul_pow]
            have : (5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) * (D : ℝ) ^ (m + 1) =
                5 * (2 * (k * m : ℝ) * (D : ℝ)) * ((k * m : ℝ) ^ m * (D : ℝ) ^ m) := by
              rw [pow_succ]; ring
            rw [this]
            have h5_nonneg : 0 ≤ 5 * ((k * m : ℝ) ^ m * (D : ℝ) ^ m) := by positivity
            nlinarith
          have hrpow_le : (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤
              (5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) * (D : ℝ) := by
            calc (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ))
                ≤ ((5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) * (D : ℝ) ^ (m + 1)) ^
                    (1 / ((k - 1 : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) h5_le (by positivity)
              _ = (5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
                    ((D : ℝ) ^ (m + 1)) ^ (1 / ((k - 1 : ℕ) : ℝ)) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ ≤ (5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) * (D : ℝ) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hD_posR.le]
                  have hexp_le : ((m + 1 : ℕ) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
                    rw [mul_one_div, div_le_one hkm1_pos]
                    exact_mod_cast (by omega : m + 1 ≤ k - 1)
                  calc (D : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)))
                      ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_ge1R hexp_le
                    _ = (D : ℝ) := Real.rpow_one _
          calc (N + 1 : ℝ) * (2 * (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)))
              ≤ (2 * (k * m : ℝ) * (D : ℝ)) *
                  (2 * ((5 * (2 * (k * m : ℝ)) * (k * m : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)) * (D : ℝ))) :=
                mul_le_mul hN1_le (mul_le_mul_of_nonneg_left hrpow_le zero_le_two)
                  (by positivity) (by positivity)
            _ = A_poly * (D : ℝ) ^ (2 : ℕ) := by simp only [A_poly, sq]; ring
        have hp_gt : (D : ℝ) ^ ε < (p t : ℝ) := by
          have h1 : (D : ℝ) ^ ε ≤ (P₀ : ℝ) := Nat.le_ceil _
          have h2 : (P₀ : ℝ) < (p t : ℝ) := by exact_mod_cast (hp_rng t).1
          linarith
        have hp_le : (p t : ℝ) ≤ (2 ^ (L + 1) : ℝ) * (D : ℝ) ^ ε := by
          have h1 : (p t : ℝ) ≤ (2 ^ L : ℝ) * (P₀ : ℝ) := by exact_mod_cast (hp_rng t).2
          have hD_eps_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ ε := Real.one_le_rpow hD_ge1R hε.le
          have hP₀_le : (P₀ : ℝ) ≤ 2 * (D : ℝ) ^ ε := by
            have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (D : ℝ) ^ ε)
            linarith
          calc (p t : ℝ) ≤ (2 ^ L : ℝ) * (2 * (D : ℝ) ^ ε) :=
                h1.trans (mul_le_mul_of_nonneg_left hP₀_le (by positivity))
            _ = (2 ^ (L + 1) : ℝ) * (D : ℝ) ^ ε := by rw [pow_succ]; ring
        have hlhs_ge : (D : ℝ) ^ (3 : ℕ) ≤ (p t : ℝ) ^ m := by
          calc (D : ℝ) ^ (3 : ℕ) = (D : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
            _ ≤ (D : ℝ) ^ ((m : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hD_ge1R hm_eps
            _ = ((D : ℝ) ^ ε) ^ m := by
                rw [mul_comm, Real.rpow_mul hD_posR.le, Real.rpow_natCast]
            _ ≤ (p t : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hp_gt.le m
        have hexp_le : (N : ℝ) * weilHeight ξ₀ / ((k - 1 : ℕ) : ℝ) +
            (p t : ℝ) * (N : ℝ) * weilHeight ξ₀ ≤
            C_exp * (D : ℝ) ^ (1 + ε) * weilHeight ξ₀ := by
          have hD_1eps : (D : ℝ) ^ (1 + ε) = (D : ℝ) * (D : ℝ) ^ ε := by
            rw [Real.rpow_add hD_posR, Real.rpow_one]
          have hD_le_1eps : (D : ℝ) ≤ (D : ℝ) ^ (1 + ε) := by
            rw [hD_1eps]
            have : 1 ≤ (D : ℝ) ^ ε := Real.one_le_rpow hD_ge1R hε.le
            nlinarith
          have h1 : (N : ℝ) / ((k - 1 : ℕ) : ℝ) + (p t : ℝ) * (N : ℝ) ≤
              C_exp * (D : ℝ) ^ (1 + ε) := by
            rw [hN_eqR, hD_1eps]
            have hterm1 : (k * m : ℝ) * (D : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
                ((k * m : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((D : ℝ) * (D : ℝ) ^ ε) := by
              have : (k * m : ℝ) * (D : ℝ) / ((k - 1 : ℕ) : ℝ) =
                  ((k * m : ℝ) / ((k - 1 : ℕ) : ℝ)) * (D : ℝ) := by ring
              rw [this]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← hD_1eps]; exact hD_le_1eps
            have hterm2 : (p t : ℝ) * ((k * m : ℝ) * (D : ℝ)) ≤
                ((2 ^ (L + 1) : ℝ) * (k * m : ℝ)) * ((D : ℝ) * (D : ℝ) ^ ε) := by
              have := mul_le_mul_of_nonneg_right hp_le (by positivity : 0 ≤ (k * m : ℝ) * (D : ℝ))
              linarith
            simp only [C_exp]; linarith
          have hh0 := weilHeight_nonneg ξ₀
          calc (N : ℝ) * weilHeight ξ₀ / ((k - 1 : ℕ) : ℝ) + (p t : ℝ) * (N : ℝ) * weilHeight ξ₀
              = ((N : ℝ) / ((k - 1 : ℕ) : ℝ) + (p t : ℝ) * (N : ℝ)) * weilHeight ξ₀ := by ring
            _ ≤ (C_exp * (D : ℝ) ^ (1 + ε)) * weilHeight ξ₀ :=
                mul_le_mul_of_nonneg_right h1 hh0
        have hcomb : (D : ℝ) ^ (3 : ℕ) ≤
            A_poly * (D : ℝ) ^ (2 : ℕ) * Real.exp (C_exp * (D : ℝ) ^ (1 + ε) * weilHeight ξ₀) := by
          calc (D : ℝ) ^ (3 : ℕ) ≤ (p t : ℝ) ^ m := hlhs_ge
            _ ≤ ((N + 1 : ℝ) * (B : ℝ)) * Real.exp ((p t : ℝ) * (N : ℝ) * weilHeight ξ₀) := hnorm
            _ ≤ ((N + 1 : ℝ) * (2 * X_val)) * Real.exp ((p t : ℝ) * (N : ℝ) * weilHeight ξ₀) := by
                gcongr
            _ = ((N + 1 : ℝ) * (2 * (5 * (N + 1 : ℝ) * (N : ℝ) ^ m) ^ (1 / ((k - 1 : ℕ) : ℝ)))) *
                  Real.exp ((N : ℝ) * weilHeight ξ₀ / ((k - 1 : ℕ) : ℝ) +
                    (p t : ℝ) * (N : ℝ) * weilHeight ξ₀) := by
                simp only [X_val]; rw [Real.exp_add]; ring
            _ ≤ (A_poly * (D : ℝ) ^ (2 : ℕ)) *
                  Real.exp (C_exp * (D : ℝ) ^ (1 + ε) * weilHeight ξ₀) := by
                exact mul_le_mul hpoly_le (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
        have hD_ge_2A : 2 * A_poly ≤ (D : ℝ) := by
          have h1 : 2 * A_poly ≤ (Nat.ceil (2 * A_poly) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (2 * A_poly) : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast le_max_right 2 _
          have h3 : (D₀ : ℝ) < (D : ℝ) := by exact_mod_cast hD_gt_D0
          linarith
        have htwo_le_exp : (2 : ℝ) ≤ Real.exp (C_exp * (D : ℝ) ^ (1 + ε) * weilHeight ξ₀) := by
          have hpos : 0 < A_poly * (D : ℝ) ^ (2 : ℕ) := by positivity
          have h1 : 2 * (A_poly * (D : ℝ) ^ (2 : ℕ)) ≤ (D : ℝ) ^ (3 : ℕ) := by
            have : (D : ℝ) ^ (3 : ℕ) = (D : ℝ) * (D : ℝ) ^ (2 : ℕ) := by ring
            rw [this]
            have : 0 ≤ (D : ℝ) ^ (2 : ℕ) := by positivity
            nlinarith
          nlinarith
        have hlog := Real.log_le_log two_pos htwo_le_exp
        rw [Real.log_exp] at hlog
        have hD_1eps_pos : 0 < (D : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hD_posR _
        have hbound : (Real.log 2 / C_exp) * (D : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ₀ := by
          rw [Real.rpow_neg hD_posR.le, ← div_eq_mul_inv, div_div,
            div_le_iff₀ (mul_pos hCexp_pos hD_1eps_pos)]
          simpa only [mul_comm (weilHeight ξ₀)] using hlog
        exact (mul_le_mul_of_nonneg_right hc_le_main (by positivity)).trans hbound
      -- Step 2: descend from arbitrary `K` to `K₀ = ℚ(ξ)`
      intro K _ _ ξ hξ_int hξ0 hnot hdeg
      have hdesc : ∀ (E : IntermediateField ℚ K) [NumberField E] (ξ₀ : E),
          (ξ₀ : K) = ξ → Module.finrank ℚ E = D →
          c * (D : ℝ) ^ (-(1 + ε)) ≤ weilHeight ξ := by
        intro E _ ξ₀ hξ₀ hrank
        have hξ₀_int : IsIntegral ℤ ξ₀ :=
          isIntegral_int_of_injective E.val.toRingHom E.val.injective (by
            change IsIntegral ℤ (ξ₀ : K)
            rwa [hξ₀])
        have hξ₀_ne : ξ₀ ≠ 0 := fun h => hξ0 (by rw [← hξ₀, h]; rfl)
        have hξ₀_not : ¬ IsOfFinOrder ξ₀ := fun h => by
          obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
          exact hnot (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
            rw [← hξ₀]; exact_mod_cast congrArg Subtype.val hpow⟩)
        have hheight_eq : weilHeight ξ = weilHeight ξ₀ := by
          rw [← hξ₀]; exact weilHeight_map_of_isIntegral E.val.toRingHom hξ₀_int
        have hmin_eq : minpoly ℚ ξ₀ = minpoly ℚ ξ := by
          have := (minpoly.algHom_eq E.val E.val.injective ξ₀).symm
          rwa [show E.val ξ₀ = ξ from hξ₀] at this
        rw [hheight_eq]
        exact hprim E ξ₀ hξ₀_int hξ₀_ne hξ₀_not (by rw [hmin_eq, hdeg]) hrank
      exact hdesc (IntermediateField.adjoin ℚ ({ξ} : Set K))
        ⟨ξ, IntermediateField.mem_adjoin_simple_self ℚ ξ⟩ rfl
        (by rw [← hdeg]; exact IntermediateField.adjoin.finrank hξ_int.tower_top)
  refine ⟨c, hc_pos, fun K _ _ ξ hξ0 hnot => ?_⟩
  by_cases hξ_int : IsIntegral ℤ ξ
  · let D := (minpoly ℚ ξ).natDegree
    have hD_le : D ≤ Module.finrank ℚ K := by
      dsimp only [D]
      rw [← IntermediateField.adjoin.finrank hξ_int.tower_top]
      exact finrank_intermediateField_le _
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      dsimp only [D]
      rw [← IntermediateField.adjoin.finrank hξ_int.tower_top]
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := IntermediateField.adjoin ℚ ({ξ} : Set K)))
    have hmono : (Module.finrank ℚ K : ℝ) ^ (-(1 + ε)) ≤ (D : ℝ) ^ (-(1 + ε)) := by
      rw [Real.rpow_neg (finrank_rat_pos K).le, Real.rpow_neg hD_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hD_pos _)
        (Real.rpow_le_rpow hD_pos.le (by exact_mod_cast hD_le) (by linarith))
    exact (mul_le_mul_of_nonneg_left hmono hc_pos.le).trans
      (hmain D K ξ hξ_int hξ0 hnot rfl)
  · have hge := weilHeight_ge_log_two_div_finrank_of_not_isIntegral hξ_int
    have hrank_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have hrpow_le : (Module.finrank ℚ K : ℝ) ^ (-(1 + ε)) ≤
        1 / (Module.finrank ℚ K : ℝ) := by
      rw [Real.rpow_neg (by linarith), one_div]
      apply inv_anti₀ (by linarith)
      calc (Module.finrank ℚ K : ℝ) = (Module.finrank ℚ K : ℝ) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ (Module.finrank ℚ K : ℝ) ^ (1 + ε) :=
            Real.rpow_le_rpow_of_exponent_le hrank_ge1 (by linarith)
    calc c * (Module.finrank ℚ K : ℝ) ^ (-(1 + ε))
        ≤ Real.log 2 * (1 / (Module.finrank ℚ K : ℝ)) :=
          mul_le_mul hc_le_log2 hrpow_le (by positivity) (Real.log_pos one_lt_two).le
      _ = Real.log 2 / (Module.finrank ℚ K : ℝ) := by ring
      _ ≤ weilHeight ξ := hge

end DobrowolskiMain

end Manuscript.D26
