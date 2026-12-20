module

public import Boyd.LowerBound.Blaschke
public import Boyd.Specialization.BalancedPairs
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open Polynomial Complex MeasureTheory Filter Topology UnitAddTorus

namespace FirstLimit

/-!
# Smyth's Lower Bound for Nonreciprocal Polynomials (Univariate and Multivariate)

Proves `449 / 258 ≤ M(P) ^ 2` (hence `0.277 < log M(P)`) for every nonreciprocal integer
polynomial `P` (`P.coeff 0 ≠ 0`, `P.reverse ≠ ±P`), and lifts the bound to multivariate
nonreciprocal Laurent polynomials via Boyd-Lawton specialization (`Manuscript.D26.boyd_lawton_poly`).
-/

/-- Pure real algebra for Smyth Case 1 (`a_{k+1} = ... = a_{2k-1} = 0`):
proves the sharp plastic-number inequality `1 - c ^ 2 - c ^ 3 ≥ 0` and hence `c ^ 2 ≤ 258 / 449`. -/
private lemma smyth_case1_alg {c dk ck d2k c2k : ℝ} {a2k : ℤ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hdiff1 : ck - dk = c)
    (hdiff2 : c2k - d2k = dk + (a2k : ℝ) * c)
    (hck : |ck| ≤ 1 - c ^ 2) (hdk : |dk| ≤ 1 - c ^ 2)
    (hc2k : |c2k + c * ck ^ 2 / (1 - c ^ 2)| ≤ (1 - c ^ 2) - ck ^ 2 / (1 - c ^ 2))
    (hd2k : |d2k + c * dk ^ 2 / (1 - c ^ 2)| ≤ (1 - c ^ 2) - dk ^ 2 / (1 - c ^ 2)) :
    c ^ 2 ≤ 258 / 449 := by
  by_cases hsmall : c ≤ 7 / 10
  · nlinarith only [hc0, hsmall]
  push Not at hsmall
  set r : ℝ := 1 - c ^ 2
  have hr : 0 < r := by dsimp only [r]; nlinarith only [hc0, hc1]
  have hck_eq : ck = dk + c := by linarith only [hdiff1]
  have hdk_lo : -r ≤ dk := (abs_le.mp hdk).1
  have hdk_hi : dk ≤ r - c := by linarith only [(abs_le.mp hck).2, hck_eq]
  have hrmc_neg : r - c < 0 := by dsimp only [r]; nlinarith only [hsmall]
  have h1 := abs_le.mp hc2k
  have h2 := abs_le.mp hd2k
  have hU_raw : c2k - d2k ≤
      -c * (ck ^ 2 - dk ^ 2) / r + (r - ck ^ 2 / r) + (r - dk ^ 2 / r) := by
    have ha : c2k ≤ -(c * ck ^ 2 / r) + (r - ck ^ 2 / r) := by linarith only [h1.2]
    have hb : -d2k ≤ c * dk ^ 2 / r + (r - dk ^ 2 / r) := by linarith only [h2.1]
    have hcomb : -(c * ck ^ 2 / r) + c * dk ^ 2 / r = -c * (ck ^ 2 - dk ^ 2) / r := by ring
    linarith only [ha, hb, hcomb]
  have hL_raw : -(c2k - d2k) ≤
      c * (ck ^ 2 - dk ^ 2) / r + (r - ck ^ 2 / r) + (r - dk ^ 2 / r) := by
    have ha : -c2k ≤ c * ck ^ 2 / r + (r - ck ^ 2 / r) := by linarith only [h1.1]
    have hb : d2k ≤ -(c * dk ^ 2 / r) + (r - dk ^ 2 / r) := by linarith only [h2.2]
    have hcomb : c * ck ^ 2 / r + -(c * dk ^ 2 / r) = c * (ck ^ 2 - dk ^ 2) / r := by ring
    linarith only [ha, hb, hcomb]
  have hU : 0 ≤ 2 * r ^ 2 - (ck ^ 2 + dk ^ 2) - c * (ck ^ 2 - dk ^ 2) - r * (dk + (a2k : ℝ) * c) := by
    have hm := mul_le_mul_of_nonneg_left hU_raw hr.le
    rw [hdiff2] at hm
    have hrhs : r * (-c * (ck ^ 2 - dk ^ 2) / r + (r - ck ^ 2 / r) + (r - dk ^ 2 / r)) =
        2 * r ^ 2 - (ck ^ 2 + dk ^ 2) - c * (ck ^ 2 - dk ^ 2) := by
      field_simp [hr.ne']; ring
    linarith only [hm, hrhs]
  have hL : 0 ≤ 2 * r ^ 2 - (ck ^ 2 + dk ^ 2) + c * (ck ^ 2 - dk ^ 2) + r * (dk + (a2k : ℝ) * c) := by
    have hm := mul_le_mul_of_nonneg_left hL_raw hr.le
    rw [hdiff2] at hm
    have hrhs : r * (c * (ck ^ 2 - dk ^ 2) / r + (r - ck ^ 2 / r) + (r - dk ^ 2 / r)) =
        2 * r ^ 2 - (ck ^ 2 + dk ^ 2) + c * (ck ^ 2 - dk ^ 2) := by
      field_simp [hr.ne']; ring
    linarith only [hm, hrhs]
  have hplastic : 0 ≤ (1 + c) * (1 - c ^ 2 - c ^ 3) := by
    rcases le_or_gt (1 : ℤ) a2k with ha_ge | ha_lt
    · have haR : (1 : ℝ) ≤ (a2k : ℝ) := by exact_mod_cast ha_ge
      have hU1 : 0 ≤ 2 * r ^ 2 - (ck ^ 2 + dk ^ 2) - c * (ck ^ 2 - dk ^ 2) - r * (dk + c) := by
        have hrc : 0 ≤ r * c * ((a2k : ℝ) - 1) :=
          mul_nonneg (mul_nonneg hr.le hc0.le) (by linarith only [haR])
        linarith only [hU, hrc]
      have hid : 2 * r ^ 2 - (ck ^ 2 + dk ^ 2) - c * (ck ^ 2 - dk ^ 2) - r * (dk + c) =
          (1 + c) * (1 - c ^ 2 - c ^ 3) - (dk + r) * (2 * dk - 2 * r + (1 + c) ^ 2) := by
        rw [hck_eq]; dsimp only [r]; ring
      have hpos1 : 0 ≤ dk + r := by linarith only [hdk_lo]
      have hpos2 : 0 ≤ 2 * dk - 2 * r + (1 + c) ^ 2 := by
        have hstep : -4 * r + (1 + c) ^ 2 ≤ 2 * dk - 2 * r + (1 + c) ^ 2 := by linarith only [hdk_lo]
        have hval : 0 ≤ -4 * (1 - c ^ 2) + (1 + c) ^ 2 := by nlinarith only [hsmall]
        dsimp only [r] at hstep; linarith only [hstep, hval]
      nlinarith only [hU1, hid, hpos1, hpos2]
    · have ha_le : a2k ≤ 0 := by omega
      have haR : (a2k : ℝ) ≤ 0 := by exact_mod_cast ha_le
      have hL0 : 0 ≤ 2 * r ^ 2 - (ck ^ 2 + dk ^ 2) + c * (ck ^ 2 - dk ^ 2) + r * dk := by
        have hrc : r * ((a2k : ℝ) * c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr.le (mul_nonpos_of_nonpos_of_nonneg haR hc0.le)
        linarith only [hL, hrc]
      have hid : 2 * r ^ 2 - (ck ^ 2 + dk ^ 2) + c * (ck ^ 2 - dk ^ 2) + r * dk =
          (1 + c) * (1 - c ^ 2 - c ^ 3) - (r - c - dk) * (-2 * (dk + r - c) + (1 - c) ^ 2) := by
        rw [hck_eq]; dsimp only [r]; ring
      have hpos1 : 0 ≤ r - c - dk := by linarith only [hdk_hi]
      have hpos2 : 0 ≤ -2 * (dk + r - c) + (1 - c) ^ 2 := by
        have : dk + r - c ≤ 0 := by linarith only [hdk_hi, hrmc_neg]
        nlinarith only [this, sq_nonneg (1 - c)]
      nlinarith only [hL0, hid, hpos1, hpos2]
  have h1c : 0 ≤ 1 - c ^ 2 - c ^ 3 := by nlinarith only [hplastic, hc0]
  have hc_le : c ≤ 755 / 1000 := by
    by_contra hgt
    push Not at hgt
    have hsq : (755 / 1000 : ℝ) ^ 2 < c ^ 2 := by nlinarith only [hgt]
    have hcube : (755 / 1000 : ℝ) ^ 3 < c ^ 3 := by nlinarith only [hgt, hsq]
    linarith only [h1c, hsq, hcube]
  nlinarith only [hc0, hc_le]

/-- Pure real algebra for Smyth Case 2 (`k < l < 2k`, `j = l - k`):
uses fixed test coefficients `t₁ = 1/2`, `t₂ = ±1/5` to deduce `c ^ 2 ≤ 258 / 449`. -/
private lemma smyth_case2_alg {c b ck dk cl dl : ℝ} {al : ℤ}
    (_hc0 : 0 < c) (hal : al ≠ 0)
    (hdiff_k : ck - dk = c)
    (hdiff_l : cl - dl = b + (al : ℝ) * c)
    (s : ℝ) (hs : s = if 0 < al then 1 else -1)
    (hf : c ^ 2 + b ^ 2 + (ck + (1 / 2) * c) ^ 2 + (cl + (1 / 2) * b + (s / 5) * c) ^ 2 ≤ 129 / 100)
    (hg : c ^ 2 + b ^ 2 + (dk - (1 / 2) * c) ^ 2 + (dl - (1 / 2) * b - (s / 5) * c) ^ 2 ≤ 129 / 100) :
    c ^ 2 ≤ 258 / 449 := by
  have hk_sq : (2 * c) ^ 2 / 2 ≤ (ck + (1 / 2) * c) ^ 2 + (dk - (1 / 2) * c) ^ 2 := by
    have hsub : (ck + (1 / 2) * c) - (dk - (1 / 2) * c) = 2 * c := by linarith only [hdiff_k]
    have hsq : ((ck + (1 / 2) * c) - (dk - (1 / 2) * c)) ^ 2 / 2 ≤
        (ck + (1 / 2) * c) ^ 2 + (dk - (1 / 2) * c) ^ 2 := by
      nlinarith only [sq_nonneg ((ck + (1 / 2) * c) + (dk - (1 / 2) * c))]
    rwa [hsub] at hsq
  set v : ℝ := ((al : ℝ) + 2 * s / 5) * c
  have hl_sq : (2 * b + v) ^ 2 / 2 ≤
      (cl + (1 / 2) * b + (s / 5) * c) ^ 2 + (dl - (1 / 2) * b - (s / 5) * c) ^ 2 := by
    have hsub : (cl + (1 / 2) * b + (s / 5) * c) - (dl - (1 / 2) * b - (s / 5) * c) = 2 * b + v := by
      dsimp only [v]; linarith only [hdiff_l]
    have hsq : ((cl + (1 / 2) * b + (s / 5) * c) - (dl - (1 / 2) * b - (s / 5) * c)) ^ 2 / 2 ≤
        (cl + (1 / 2) * b + (s / 5) * c) ^ 2 + (dl - (1 / 2) * b - (s / 5) * c) ^ 2 := by
      nlinarith only [sq_nonneg ((cl + (1 / 2) * b + (s / 5) * c) + (dl - (1 / 2) * b - (s / 5) * c))]
    rwa [hsub] at hsq
  have hsum : 4 * c ^ 2 + 2 * b ^ 2 + (2 * b + v) ^ 2 / 2 ≤ 129 / 50 := by
    linarith only [hf, hg, hk_sq, hl_sq]
  have hcomp : v ^ 2 / 4 ≤ 2 * b ^ 2 + (2 * b + v) ^ 2 / 2 := by
    nlinarith only [sq_nonneg (2 * b + v / 2)]
  have hv_sq : (49 / 25 : ℝ) * c ^ 2 ≤ v ^ 2 := by
    have habs : (7 / 5 : ℝ) ≤ |(al : ℝ) + 2 * s / 5| := by
      rcases lt_or_gt_of_ne hal with hneg | hpos
      · have hs1 : s = -1 := by rw [hs, ite_eq_right_iff.mpr (by omega)]
        have hal1 : (al : ℝ) ≤ -1 := by exact_mod_cast (show al ≤ -1 by omega)
        rw [hs1, abs_of_neg (by linarith only [hal1])]
        linarith only [hal1]
      · have hs1 : s = 1 := by rw [hs, ite_eq_left_iff.mpr (fun h => absurd hpos h)]
        have hal1 : (1 : ℝ) ≤ (al : ℝ) := by exact_mod_cast (show 1 ≤ al by omega)
        rw [hs1, abs_of_pos (by linarith only [hal1])]
        linarith only [hal1]
    have hsq1 : (49 / 25 : ℝ) ≤ ((al : ℝ) + 2 * s / 5) ^ 2 := by
      have := sq_le_sq' (by linarith only [habs]) habs
      rw [sq_abs] at this
      linarith only [this]
    dsimp only [v]
    rw [mul_pow]
    nlinarith only [hsq1, sq_nonneg c]
  nlinarith only [hsum, hcomp, hv_sq]

/-- Helper: Cauchy product of `a` with `1 + C t₁ * X ^ k + C t₂ * X ^ l` at `{0, j, k, l}`
when `1 ≤ j`, `j < k`, and `l = k + j`. -/
private lemma smyth_cprod_case2 (a : ℕ → ℂ) (t₁ t₂ : ℂ) {j k l : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) (hl : l = k + j) :
    let Q := (1 : ℂ[X]) + C t₁ * X ^ k + C t₂ * X ^ l
    cprod a (polySeq Q) 0 = a 0 ∧
    cprod a (polySeq Q) j = a j ∧
    cprod a (polySeq Q) k = a k + t₁ * a 0 ∧
    cprod a (polySeq Q) l = a l + t₁ * a j + t₂ * a 0 ∧
    ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 ≤ 1 + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 := by
  intro Q
  have hQ_coeff : ∀ m : ℕ, Q.coeff m =
      (if m = 0 then 1 else 0) + (if m = k then t₁ else 0) + (if m = l then t₂ else 0) := by
    intro m; simp [Q, Polynomial.coeff_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [cprod, polySeq, hQ_coeff, show 0 ≠ k by omega, show 0 ≠ l by omega]
  · unfold cprod polySeq
    have hj_mem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ i ∈ (Finset.range (j + 1)).erase j, a i * Q.coeff (j - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [hQ_coeff]
      simp [show j - i ≠ 0 by omega, show j - i ≠ k by omega, show j - i ≠ l by omega]
    rw [hrest, add_zero, Nat.sub_self, hQ_coeff 0]
    simp [show 0 ≠ k by omega, show 0 ≠ l by omega]
  · unfold cprod polySeq
    have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have h0_mem : 0 ∈ (Finset.range (k + 1)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ i ∈ ((Finset.range (k + 1)).erase k).erase 0, a i * Q.coeff (k - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [hQ_coeff]
      simp [show k - i ≠ 0 by omega, show k - i ≠ k by omega, show k - i ≠ l by omega]
    rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, hQ_coeff 0, hQ_coeff k]
    simp [show 0 ≠ k by omega, show 0 ≠ l by omega, show k ≠ 0 by omega, show k ≠ l by omega]
    ring
  · unfold cprod polySeq
    have hl_mem : l ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hl_mem]
    have hj_mem : j ∈ (Finset.range (l + 1)).erase l :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have h0_mem : 0 ∈ ((Finset.range (l + 1)).erase l).erase j :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ i ∈ (((Finset.range (l + 1)).erase l).erase j).erase 0, a i * Q.coeff (l - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [hQ_coeff]
      simp [show l - i ≠ 0 by omega, show l - i ≠ k by omega, show l - i ≠ l by omega]
    rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, show l - j = k by omega,
      hQ_coeff 0, hQ_coeff k, hQ_coeff l]
    simp [show 0 ≠ k by omega, show 0 ≠ l by omega, show k ≠ 0 by omega,
      show k ≠ l by omega, show l ≠ 0 by omega, show l ≠ k by omega]
    ring
  · have hsub : Q.support ⊆ ({0, k, l} : Finset ℕ) := by
      intro m hm
      have hne := Polynomial.mem_support_iff.mp hm
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hne (by simp [hQ_coeff, hnot.1, hnot.2.1, hnot.2.2])
    calc ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2
        ≤ ∑ m ∈ ({0, k, l} : Finset ℕ), ‖Q.coeff m‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = ‖Q.coeff 0‖ ^ 2 + ‖Q.coeff k‖ ^ 2 + ‖Q.coeff l‖ ^ 2 := by
          rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : k ≠ l), add_assoc]
      _ = 1 + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 := by
          simp [hQ_coeff, show 0 ≠ k by omega, show 0 ≠ l by omega,
            show k ≠ 0 by omega, show k ≠ l by omega, show l ≠ 0 by omega, show l ≠ k by omega]

/-- Formal integer power series quotient `P / Q` when `Q.coeff 0 = 1`. -/
private def smythQuotInt (P Q : ℤ[X]) : ℕ → ℤ
  | 0 => P.coeff 0
  | n + 1 => P.coeff (n + 1) -
      ∑ k ∈ (Finset.range (n + 1)).attach, smythQuotInt P Q k.1 * Q.coeff (n + 1 - k.1)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp k.2

private lemma smythQuotInt_zero (P Q : ℤ[X]) : smythQuotInt P Q 0 = P.coeff 0 := by
  rw [smythQuotInt]

private lemma smythQuotInt_succ (P Q : ℤ[X]) (n : ℕ) :
    smythQuotInt P Q (n + 1) = P.coeff (n + 1) -
      ∑ k ∈ Finset.range (n + 1), smythQuotInt P Q k * Q.coeff (n + 1 - k) := by
  rw [smythQuotInt]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) (fun k => smythQuotInt P Q k * Q.coeff (n + 1 - k))

private lemma smythQuotInt_spec (P Q : ℤ[X]) (hQ0 : Q.coeff 0 = 1) :
    cprod (fun n => (smythQuotInt P Q n : ℂ)) (polySeq (Q.map (Int.castRingHom ℂ))) =
      polySeq (P.map (Int.castRingHom ℂ)) := by
  ext n
  have hZ : ∑ k ∈ Finset.range (n + 1), smythQuotInt P Q k * Q.coeff (n - k) = P.coeff n := by
    rcases n with _ | n
    · simp [smythQuotInt_zero, hQ0]
    · rw [Finset.sum_range_succ, Nat.sub_self, hQ0, mul_one, smythQuotInt_succ]
      ring
  simp only [cprod, polySeq, Polynomial.coeff_map, eq_intCast]
  exact_mod_cast hZ

/-- For any `P : ℤ[X]` and `‖z‖ = 1`, `‖(P.reverse.map ℂ).eval z‖ = ‖(P.map ℂ).eval z‖`. -/
lemma norm_eval_reverse_eq (P : ℤ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(P.reverse.map (Int.castRingHom ℂ)).eval z‖ = ‖(P.map (Int.castRingHom ℂ)).eval z‖ := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hconj : z⁻¹ = starRingEnd ℂ z := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    exact mul_left_cancel₀ hz0 ((mul_inv_cancel₀ hz0).trans hmul.symm)
  set d := P.natDegree
  have hdeg_le : P.reverse.natDegree ≤ d := by
    rw [Polynomial.reverse]
    simpa [d] using (Polynomial.natDegree_reflect_le (p := P) (N := d))
  have hrev_eval : (P.reverse.map (Int.castRingHom ℂ)).eval z =
      z ^ d * (P.map (Int.castRingHom ℂ)).eval z⁻¹ := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by
      have h1 : (P.reverse.map (Int.castRingHom ℂ)).natDegree ≤ P.reverse.natDegree :=
        Polynomial.natDegree_map_le
      omega)]
    rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by
      have h1 : (P.map (Int.castRingHom ℂ)).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_map_le
      omega)]
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : d + 1 - 1 - i = d - i := by omega
    rw [hsub, Polynomial.coeff_map, Polynomial.coeff_map, eq_intCast, eq_intCast]
    have hcoeff : P.reverse.coeff (d - i) = P.coeff i := by
      have h1 := Polynomial.coeff_reverse P (d - i)
      rw [Polynomial.revAt_le (by omega : d - i ≤ d), show d - (d - i) = i by omega] at h1
      exact h1
    rw [hcoeff]
    have hpow : z ^ d * (z⁻¹) ^ i = z ^ (d - i) := by
      have hd_eq : d = (d - i) + i := by omega
      conv_lhs => rw [hd_eq, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    calc ((P.coeff i : ℤ) : ℂ) * z ^ (d - i)
        = ((P.coeff i : ℤ) : ℂ) * (z ^ d * (z⁻¹) ^ i) := by rw [hpow]
      _ = z ^ d * (((P.coeff i : ℤ) : ℂ) * (z⁻¹) ^ i) := by ring
  have hmap_conj : (P.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (Int.castRingHom ℂ)).eval z) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_mul, map_pow]
  rw [hrev_eval, hconj, hmap_conj, norm_mul, norm_pow, hz, one_pow, one_mul, RCLike.norm_conj]

/-- Auxiliary core step for normalized pair `P₀, Q₀ : ℤ[X]` with `P₀(0) = Q₀(0) = 1`,
equal modulus on `‖z‖ = 1`, and positive leading quotient coefficient `a k ≥ 1`. -/
private lemma smyth_core_bound {P₀ Q₀ : ℤ[X]} (hP0 : P₀.coeff 0 = 1) (hQ0 : Q₀.coeff 0 = 1)
    (heq : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(Q₀.map (Int.castRingHom ℂ)).eval z‖ = ‖(P₀.map (Int.castRingHom ℂ)).eval z‖)
    {k : ℕ} (hk : 1 ≤ k) (hzero : ∀ m, 1 ≤ m → m < k → smythQuotInt P₀ Q₀ m = 0)
    (hak_pos : 1 ≤ smythQuotInt P₀ Q₀ k) :
    (449 : ℝ) / 258 ≤ M P₀ ^ 2 := by
  set F : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  set G : ℂ[X] := Q₀.map (Int.castRingHom ℂ)
  have hF0 : F.eval 0 = 1 := by simp [F, ← coeff_zero_eq_eval_zero, hP0]
  have hG0 : G.eval 0 = 1 := by simp [G, ← coeff_zero_eq_eval_zero, hQ0]
  have hFne : F ≠ 0 := by intro h; rw [h, eval_zero] at hF0; norm_num at hF0
  have hG0_coeff : polySeq G 0 ≠ 0 := by simp [polySeq, coeff_zero_eq_eval_zero, hG0]
  have hFconj : F.map (starRingEnd ℂ) = F := by
    ext n; simp [F, Polynomial.coeff_map]
  have hGconj : G.map (starRingEnd ℂ) = G := by
    ext n; simp [G, Polynomial.coeff_map]
  obtain ⟨f, g, hf_sum, hg_sum, _, _, hf0, hg0, hf_norm, hg_norm, hcross, hreal⟩ :=
    blaschke_pair hFne heq
  obtain ⟨hf_real, hg_real⟩ := hreal hFconj hGconj
  set H : ℝ := F.mahlerMeasure
  have hH_eq : H = M P₀ := rfl
  have hH_pos : 0 < H := Polynomial.mahlerMeasure_pos_of_ne_zero hFne
  have hH_ge1 : 1 ≤ H := by
    have hP0_ne : P₀ ≠ 0 := by intro h; rw [h, coeff_zero] at hP0; norm_num at hP0
    have hlc : (1 : ℝ) ≤ ‖F.leadingCoeff‖ := by
      have hlc_eq : F.leadingCoeff = (P₀.leadingCoeff : ℂ) := by
        dsimp only [F]
        rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
        rfl
      rw [hlc_eq, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP0_ne)
    exact hlc.trans (Polynomial.leadingCoeff_le_mahlerMeasure F)
  -- Formal quotient relation `f = cprod a g`.
  set a : ℕ → ℤ := smythQuotInt P₀ Q₀
  have ha0 : a 0 = 1 := by rw [show a 0 = smythQuotInt P₀ Q₀ 0 from rfl, smythQuotInt_zero, hP0]
  have hf_eq_ag : f = cprod (fun n => (a n : ℂ)) g := by
    apply cprod_left_injective hG0_coeff
    calc cprod (polySeq G) f
        = cprod f (polySeq G) := cprod_comm _ _
      _ = cprod g (polySeq F) := hcross
      _ = cprod g (cprod (fun n => (a n : ℂ)) (polySeq G)) := by
            rw [← smythQuotInt_spec P₀ Q₀ hQ0]
      _ = cprod (cprod (fun n => (a n : ℂ)) (polySeq G)) g := cprod_comm _ _
      _ = cprod (cprod (polySeq G) (fun n => (a n : ℂ))) g := by rw [cprod_comm (fun n => (a n : ℂ))]
      _ = cprod (polySeq G) (cprod (fun n => (a n : ℂ)) g) := cprod_assoc _ _ _
  -- Normalized series `fn = f / H`, `gn = g / H` bounded by `1` on `‖z‖ = 1`.
  let fn : ℕ → ℂ := fun n => f n / (H : ℂ)
  let gn : ℕ → ℂ := fun n => g n / (H : ℂ)
  have hfn_sum : Summable (fun n => ‖fn n‖) := by
    have := hf_sum.mul_right (1 / H)
    refine this.congr fun n => ?_
    dsimp only [fn]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos]
    ring
  have hgn_sum : Summable (fun n => ‖gn n‖) := by
    have := hg_sum.mul_right (1 / H)
    refine this.congr fun n => ?_
    dsimp only [gn]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos]
    ring
  have hfn_bd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries fn z‖ ≤ 1 := fun z hz => by
    have hev : evalSeries fn z = evalSeries f z / (H : ℂ) := by
      unfold evalSeries; dsimp only [fn]
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, tsum_mul_right]
    rw [hev, norm_div, hf_norm z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos,
      div_self hH_pos.ne']
  have hgn_bd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries gn z‖ ≤ 1 := fun z hz => by
    have hev : evalSeries gn z = evalSeries g z / (H : ℂ) := by
      unfold evalSeries; dsimp only [gn]
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, tsum_mul_right]
    rw [hev, norm_div, hg_norm z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos,
      div_self hH_pos.ne']
  -- Real coefficient sequences `c n = (fn n).re`, `d n = (gn n).re`.
  let c : ℕ → ℝ := fun n => (fn n).re
  let d : ℕ → ℝ := fun n => (gn n).re
  have hfn_eq_c : ∀ n, fn n = (c n : ℂ) := fun n => by
    have hconj : starRingEnd ℂ (fn n) = fn n := by
      dsimp only [fn]; rw [map_div₀, hf_real n, Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hgn_eq_d : ∀ n, gn n = (d n : ℂ) := fun n => by
    have hconj : starRingEnd ℂ (gn n) = gn n := by
      dsimp only [gn]; rw [map_div₀, hg_real n, Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hc0_eq : c 0 = 1 / H := by
    dsimp only [c, fn]; rw [hf0, hF0, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hd0_eq : d 0 = 1 / H := by
    dsimp only [d, gn]; rw [hg0, hG0, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hc0_pos : 0 < c 0 := by rw [hc0_eq]; positivity
  -- Real Cauchy product relation `c n = ∑ m ∈ range (n+1), (a m : ℝ) * d (n - m)`.
  have hcd_rel : ∀ n : ℕ, c n = ∑ m ∈ Finset.range (n + 1), (a m : ℝ) * d (n - m) := fun n => by
    have h1 := congrFun hf_eq_ag n
    have h2 : fn n = ∑ m ∈ Finset.range (n + 1), (a m : ℂ) * gn (n - m) := by
      dsimp only [fn, gn]; rw [h1, cprod, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hre := congrArg Complex.re h2
    rw [Complex.re_sum] at hre
    rw [show (fn n).re = c n from rfl] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hgn_eq_d (n - m), ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- `c n = d n` for `n < k`, and `c k - d k = (a k : ℝ) * c 0`.
  have hcd_lt : ∀ n < k, c n = d n := fun n hn => by
    rw [hcd_rel n, Finset.sum_eq_single 0]
    · simp [ha0]
    · intro m hm hm0
      have hm_lt : m < k := by have := Finset.mem_range.mp hm; omega
      rw [hzero m (by omega) hm_lt]; simp
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  have hcd_k : c k - d k = (a k : ℝ) * c 0 := by
    rw [hcd_rel k]
    have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have h0_mem : 0 ∈ (Finset.range (k + 1)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ m ∈ ((Finset.range (k + 1)).erase k).erase 0, (a m : ℝ) * d (k - m) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hm
      rw [hzero m (by omega) (by omega)]; simp
    rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, ha0, Int.cast_one, one_mul, hd0_eq, ← hc0_eq]
    ring
  -- Wiener bounds `|c k| ≤ 1 - (c 0)^2`, `|d k| ≤ 1 - (c 0)^2`.
  have hck_bd : |c k| ≤ 1 - c 0 ^ 2 := by
    have hw := wiener_coeff_bound hfn_sum zero_lt_one hfn_bd hk
    rw [hfn_eq_c k, hfn_eq_c 0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hc0_pos, div_one] at hw
    exact hw
  have hdk_bd : |d k| ≤ 1 - c 0 ^ 2 := by
    have hw := wiener_coeff_bound hgn_sum zero_lt_one hgn_bd hk
    rw [hgn_eq_d k, hgn_eq_d 0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hd0_eq, ← hc0_eq, abs_of_pos hc0_pos, div_one] at hw
    exact hw
  -- Exclude `c 0 = 1` (so `c 0 < 1`).
  have hc0_lt1 : c 0 < 1 := by
    have hle1 : c 0 ≤ 1 := by rw [hc0_eq]; exact div_le_one_of_le₀ hH_ge1 hH_pos.le
    rcases lt_or_eq_of_le hle1 with hlt | heq1
    · exact hlt
    · exfalso
      have hck0 : c k = 0 := abs_nonpos_iff.mp (by nlinarith only [hck_bd, heq1])
      have hdk0 : d k = 0 := abs_nonpos_iff.mp (by nlinarith only [hdk_bd, heq1])
      have haR : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast hak_pos
      nlinarith only [hcd_k, hck0, hdk0, heq1, haR]
  -- It suffices to show `(c 0) ^ 2 ≤ 258 / 449`.
  suffices hc_sq : c 0 ^ 2 ≤ 258 / 449 by
    rw [hc0_eq, one_div, inv_pow] at hc_sq
    have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH_pos
    rw [inv_le_iff_one_le_mul₀ hH2] at hc_sq
    rw [← hH_eq]
    linarith only [hc_sq]
  -- Subcase 0: `a k ≥ 2`.
  by_cases hak2 : 2 ≤ a k
  · have haR : (2 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast hak2
    have h1 : 2 * c 0 ≤ c k - d k := by nlinarith only [hcd_k, haR, hc0_pos]
    have h2 : c k - d k ≤ 2 * (1 - c 0 ^ 2) := by
      linarith only [(abs_le.mp hck_bd).2, (abs_le.mp hdk_bd).1]
    nlinarith only [h1, h2, hc0_pos]
  -- Now `a k = 1`.
  have hak1 : a k = 1 := by omega
  have hcd_k1 : c k - d k = c 0 := by rw [hcd_k, hak1, Int.cast_one, one_mul]
  -- Split on whether there exists `l` with `k < l < 2 * k` and `a l ≠ 0`.
  by_cases hex_l : ∃ l, k < l ∧ l < 2 * k ∧ a l ≠ 0
  · -- Case 2: pick the minimal such `l`.
    classical
    let l := Nat.find hex_l
    have hl_spec : k < l ∧ l < 2 * k ∧ a l ≠ 0 := Nat.find_spec hex_l
    have hl_min : ∀ m, k < m → m < l → a m = 0 := fun m hkm hml => by
      by_contra hne
      exact Nat.find_min hex_l hml ⟨hkm, hml.trans hl_spec.2.1, hne⟩
    set j : ℕ := l - k
    have hj_pos : 1 ≤ j := by omega
    have hjk : j < k := by omega
    have hl_eq : l = k + j := by omega
    have hcj_eq : c j = d j := hcd_lt j hjk
    have hcd_l : c l - d l = d j + (a l : ℝ) * c 0 := by
      rw [hcd_rel l]
      have hl_mem : l ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hl_mem]
      have hk_mem : k ∈ (Finset.range (l + 1)).erase l :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have h0_mem : 0 ∈ ((Finset.range (l + 1)).erase l).erase k :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hrest : ∑ m ∈ (((Finset.range (l + 1)).erase l).erase k).erase 0, (a m : ℝ) * d (l - m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hm
        by_cases hmk : m < k
        · rw [hzero m (by omega) hmk]; simp
        · rw [hl_min m (by omega) (by omega)]; simp
      rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, show l - k = j from rfl,
        ha0, hak1, Int.cast_one, one_mul, one_mul, hd0_eq, ← hc0_eq]
      ring
    set s : ℝ := if 0 < a l then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    let t₁ : ℂ := ((1 / 2 : ℝ) : ℂ)
    let t₂ : ℂ := ((s / 5 : ℝ) : ℂ)
    have hnorm_t : 1 + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 = 129 / 100 := by
      dsimp only [t₁, t₂]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have : (s / 5) ^ 2 = 1 / 25 := by rw [div_pow, hs_sq]; norm_num
      linarith only [this]
    have hnorm_nt : 1 + ‖-t₁‖ ^ 2 + ‖-t₂‖ ^ 2 = 129 / 100 := by
      rw [norm_neg, norm_neg]; exact hnorm_t
    have hcard4 : ∀ (u : ℕ → ℂ),
        ∑ n ∈ ({0, j, k, l} : Finset ℕ), ‖u n‖ ^ 2 =
          ‖u 0‖ ^ 2 + ‖u j‖ ^ 2 + ‖u k‖ ^ 2 + ‖u l‖ ^ 2 := fun u => by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_pair (by omega : k ≠ l)]
      ring
    -- Apply `parseval_contraction` to `fn` with `(t₁, t₂)` and `gn` with `(-t₁, -t₂)`.
    have hf_con : c 0 ^ 2 + d j ^ 2 + (c k + (1 / 2) * c 0) ^ 2 +
        (c l + (1 / 2) * d j + (s / 5) * c 0) ^ 2 ≤ 129 / 100 := by
      set Q := (1 : ℂ[X]) + C t₁ * X ^ k + C t₂ * X ^ l
      have hcon := parseval_contraction hfn_sum zero_le_one hfn_bd Q ({0, j, k, l} : Finset ℕ)
      rw [one_pow, one_mul, hcard4] at hcon
      obtain ⟨h0, hj_c, hk_c, hl_c, hQ⟩ := smyth_cprod_case2 fn t₁ t₂ hj_pos hjk hl_eq
      rw [h0, hj_c, hk_c, hl_c] at hcon
      have hle := hcon.trans (hQ.trans_eq hnorm_t)
      rw [hfn_eq_c 0, hfn_eq_c j, hfn_eq_c k, hfn_eq_c l, hcj_eq] at hle
      dsimp only [t₁, t₂] at hle
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at hle
      exact hle
    have hg_con : c 0 ^ 2 + d j ^ 2 + (d k - (1 / 2) * c 0) ^ 2 +
        (d l - (1 / 2) * d j - (s / 5) * c 0) ^ 2 ≤ 129 / 100 := by
      set Q := (1 : ℂ[X]) + C (-t₁) * X ^ k + C (-t₂) * X ^ l
      have hcon := parseval_contraction hgn_sum zero_le_one hgn_bd Q ({0, j, k, l} : Finset ℕ)
      rw [one_pow, one_mul, hcard4] at hcon
      obtain ⟨h0, hj_c, hk_c, hl_c, hQ⟩ := smyth_cprod_case2 gn (-t₁) (-t₂) hj_pos hjk hl_eq
      rw [h0, hj_c, hk_c, hl_c] at hcon
      have hle := hcon.trans (hQ.trans_eq hnorm_nt)
      rw [hgn_eq_d 0, hgn_eq_d j, hgn_eq_d k, hgn_eq_d l, hd0_eq, ← hc0_eq] at hle
      dsimp only [t₁, t₂] at hle
      simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, sq_abs] at hle
      convert hle using 1
      ring
    exact smyth_case2_alg hc0_pos hl_spec.2.2 hcd_k1 hcd_l s rfl hf_con hg_con
  · -- Case 1: `a m = 0` for all `k < m < 2 * k`.
    push Not at hex_l
    have hcd_2k : c (2 * k) - d (2 * k) = d k + (a (2 * k) : ℝ) * c 0 := by
      rw [hcd_rel (2 * k)]
      have h2k_mem : 2 * k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h2k_mem]
      have hk_mem : k ∈ (Finset.range (2 * k + 1)).erase (2 * k) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have h0_mem : 0 ∈ ((Finset.range (2 * k + 1)).erase (2 * k)).erase k :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hrest : ∑ m ∈ (((Finset.range (2 * k + 1)).erase (2 * k)).erase k).erase 0,
          (a m : ℝ) * d (2 * k - m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hm
        by_cases hmk : m < k
        · rw [hzero m (by omega) hmk]; simp
        · rw [hex_l m (by omega) (by omega)]; simp
      rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, show 2 * k - k = k by omega,
        ha0, hak1, Int.cast_one, one_mul, one_mul, hd0_eq, ← hc0_eq]
      ring
    have hsp_f := schwarz_pick_second_coeff_norm hfn_sum hfn_bd hc0_pos hc0_lt1 (hfn_eq_c 0) hk
    have hsp_g := schwarz_pick_second_coeff_norm hgn_sum hgn_bd hc0_pos hc0_lt1
      (by rw [hgn_eq_d 0, hd0_eq, ← hc0_eq]) hk
    have hr_pos : 0 < 1 - c 0 ^ 2 := by nlinarith only [hc0_pos, hc0_lt1]
    have hc2k_bd : |c (2 * k) + c 0 * c k ^ 2 / (1 - c 0 ^ 2)| ≤
        (1 - c 0 ^ 2) - c k ^ 2 / (1 - c 0 ^ 2) := by
      have h2 := hsp_f.2
      rw [hfn_eq_c k, hfn_eq_c (2 * k)] at h2
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2
      rw [abs_div, abs_div, abs_of_pos hr_pos, div_pow, sq_abs, div_le_iff₀ hr_pos] at h2
      have hrhs : (1 - c k ^ 2 / (1 - c 0 ^ 2) ^ 2) * (1 - c 0 ^ 2) =
          (1 - c 0 ^ 2) - c k ^ 2 / (1 - c 0 ^ 2) := by
        field_simp [hr_pos.ne']
      linarith only [h2, hrhs]
    have hd2k_bd : |d (2 * k) + c 0 * d k ^ 2 / (1 - c 0 ^ 2)| ≤
        (1 - c 0 ^ 2) - d k ^ 2 / (1 - c 0 ^ 2) := by
      have h2 := hsp_g.2
      rw [hgn_eq_d k, hgn_eq_d (2 * k)] at h2
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2
      rw [abs_div, abs_div, abs_of_pos hr_pos, div_pow, sq_abs, div_le_iff₀ hr_pos] at h2
      have hrhs : (1 - d k ^ 2 / (1 - c 0 ^ 2) ^ 2) * (1 - c 0 ^ 2) =
          (1 - c 0 ^ 2) - d k ^ 2 / (1 - c 0 ^ 2) := by
        field_simp [hr_pos.ne']
      linarith only [h2, hrhs]
    exact smyth_case1_alg hc0_pos hc0_lt1 hcd_k1 hcd_2k hck_bd hdk_bd hc2k_bd hd2k_bd

/-- Univariate Smyth lower bound: every nonreciprocal integer polynomial `P` with `P(0) ≠ 0`
satisfies `449 / 258 ≤ M(P) ^ 2`. -/
theorem smyth_univariate_sq {P : ℤ[X]} (hP0 : P.coeff 0 ≠ 0)
    (hpos : P.reverse ≠ P) (hneg : P.reverse ≠ -P) :
    (449 : ℝ) / 258 ≤ M P ^ 2 := by
  have hPne : P ≠ 0 := by intro h; rw [h, coeff_zero] at hP0; exact hP0 rfl
  have hM_rev : M P.reverse = M P := by
    unfold M
    have hne1 : P.reverse.map (Int.castRingHom ℂ) ≠ 0 := by
      intro hz
      have hrev0 : P.reverse = 0 :=
        Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using hz)
      have hlc : P.leadingCoeff = 0 := by
        have := congrArg (fun Q : ℤ[X] => Q.coeff 0) hrev0
        simpa [Polynomial.coeff_zero_reverse] using this
      exact Polynomial.leadingCoeff_ne_zero.mpr hPne hlc
    have hne2 : P.map (Int.castRingHom ℂ) ≠ 0 := by
      intro hz
      exact hPne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using hz))
    rw [Polynomial.mahlerMeasure_def_of_ne_zero hne1, Polynomial.mahlerMeasure_def_of_ne_zero hne2]
    apply congrArg Real.exp
    apply congrArg ((2 * Real.pi)⁻¹ * ·)
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    apply congrArg Real.log
    exact norm_eval_reverse_eq P (by simp [circleMap])
  have hM_ge_lc : (|P.leadingCoeff| : ℝ) ≤ M P := by
    have h1 := Polynomial.leadingCoeff_le_mahlerMeasure (P.map (Int.castRingHom ℂ))
    have hlc_eq : (P.map (Int.castRingHom ℂ)).leadingCoeff = (P.leadingCoeff : ℂ) := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; rfl
    rw [hlc_eq, Complex.norm_intCast] at h1
    simpa [M] using h1
  have hM_ge_c0 : (|P.coeff 0| : ℝ) ≤ M P := by
    have h1 := Polynomial.leadingCoeff_le_mahlerMeasure (P.reverse.map (Int.castRingHom ℂ))
    have hrev_lc : P.reverse.leadingCoeff = P.coeff 0 := by
      have hd : P.reverse.natDegree = P.natDegree := by
        apply le_antisymm
        · rw [Polynomial.reverse]; simpa using (Polynomial.natDegree_reflect_le (p := P) (N := P.natDegree))
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
          exact hP0
      rw [Polynomial.leadingCoeff, hd, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hlc_eq : (P.reverse.map (Int.castRingHom ℂ)).leadingCoeff = (P.coeff 0 : ℂ) := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hrev_lc]; rfl
    rw [hlc_eq, Complex.norm_intCast] at h1
    rw [← hM_rev]
    simpa [M] using h1
  -- If `|leadingCoeff| ≥ 2` or `|coeff 0| ≥ 2`, then `M P ≥ 2`.
  by_cases hbig_lc : 2 ≤ |P.leadingCoeff|
  · have h2 : (2 : ℝ) ≤ M P := le_trans (by exact_mod_cast hbig_lc) hM_ge_lc
    nlinarith only [h2]
  by_cases hbig_c0 : 2 ≤ |P.coeff 0|
  · have h2 : (2 : ℝ) ≤ M P := le_trans (by exact_mod_cast hbig_c0) hM_ge_c0
    nlinarith only [h2]
  -- Otherwise `|P.leadingCoeff| = 1` and `|P.coeff 0| = 1`.
  have hlc_nz : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hc0_abs : |P.coeff 0| = 1 := by
    have := Int.one_le_abs hP0; omega
  have hlc_abs : |P.leadingCoeff| = 1 := by
    have := Int.one_le_abs hlc_nz; omega
  set s₁ : ℤ := P.coeff 0
  set s₂ : ℤ := P.leadingCoeff
  have hs₁_sq : s₁ * s₁ = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc0_abs with h | h <;> simp [s₁, h]
  have hs₂_sq : s₂ * s₂ = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hlc_abs with h | h <;> simp [s₂, h]
  set P₀ : ℤ[X] := C s₁ * P
  set Q₀ : ℤ[X] := C s₂ * P.reverse
  have hP0_c0 : P₀.coeff 0 = 1 := by simp [P₀, s₁, hs₁_sq]
  have hQ0_c0 : Q₀.coeff 0 = 1 := by
    simp [Q₀, Polynomial.coeff_zero_reverse, s₂, hs₂_sq]
  have hPQ_ne : P₀ ≠ Q₀ := by
    intro heq
    have hmul : C s₂ * P₀ = C s₂ * Q₀ := congrArg (C s₂ * ·) heq
    simp only [P₀, Q₀, ← mul_assoc, ← C_mul, hs₂_sq, map_one, one_mul] at hmul
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (show |s₂ * s₁| = 1 by rw [abs_mul, hlc_abs, hc0_abs]; norm_num) with h | h
    · rw [h, map_one, one_mul] at hmul; exact hpos hmul.symm
    · rw [h, map_neg, map_one, neg_one_mul] at hmul; exact hneg hmul.symm
  have hnorm_PQ : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(Q₀.map (Int.castRingHom ℂ)).eval z‖ = ‖(P₀.map (Int.castRingHom ℂ)).eval z‖ := fun z hz => by
    dsimp only [P₀, Q₀]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
      eval_mul, eval_C, eval_mul, eval_C, norm_mul, norm_mul]
    have h1 : ‖(Int.castRingHom ℂ) s₁‖ = 1 := by
      change ‖(s₁ : ℂ)‖ = 1; rw [Complex.norm_intCast]; exact_mod_cast hc0_abs
    have h2 : ‖(Int.castRingHom ℂ) s₂‖ = 1 := by
      change ‖(s₂ : ℂ)‖ = 1; rw [Complex.norm_intCast]; exact_mod_cast hlc_abs
    rw [h1, h2, one_mul, one_mul, norm_eval_reverse_eq P hz]
  have hMP0 : M P₀ = M P := by
    unfold M; dsimp only [P₀]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_const]
    have h1 : ‖(Int.castRingHom ℂ) s₁‖ = 1 := by
      change ‖(s₁ : ℂ)‖ = 1; rw [Complex.norm_intCast]; exact_mod_cast hc0_abs
    rw [h1, one_mul]
  have hMQ0 : M Q₀ = M P := by
    rw [← hM_rev]
    unfold M; dsimp only [Q₀]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_const]
    have h2 : ‖(Int.castRingHom ℂ) s₂‖ = 1 := by
      change ‖(s₂ : ℂ)‖ = 1; rw [Complex.norm_intCast]; exact_mod_cast hlc_abs
    rw [h2, one_mul]
  -- Find the first index `k ≥ 1` where `smythQuotInt P₀ Q₀ k ≠ 0`.
  have hex_k : ∃ n, 1 ≤ n ∧ smythQuotInt P₀ Q₀ n ≠ 0 := by
    by_contra hall
    push Not at hall
    have ha_one : (fun n => (smythQuotInt P₀ Q₀ n : ℂ)) = polySeq 1 := by
      ext n
      rcases n with _ | n
      · simp [smythQuotInt, hP0_c0, polySeq]
      · simp [hall (n + 1) (by omega), polySeq, Polynomial.coeff_one]
    have hspec := smythQuotInt_spec P₀ Q₀ hQ0_c0
    rw [ha_one, cprod_polySeq_one_left] at hspec
    have hmap_eq : Q₀.map (Int.castRingHom ℂ) = P₀.map (Int.castRingHom ℂ) := by
      ext n; exact congrFun hspec n
    exact hPQ_ne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hmap_eq.symm)
  classical
  let k := Nat.find hex_k
  have hk_spec : 1 ≤ k ∧ smythQuotInt P₀ Q₀ k ≠ 0 := Nat.find_spec hex_k
  have hk_zero : ∀ m, 1 ≤ m → m < k → smythQuotInt P₀ Q₀ m = 0 := fun m hm1 hmk => by
    by_contra hne
    exact Nat.find_min hex_k hmk ⟨hm1, hne⟩
  rcases lt_or_gt_of_ne hk_spec.2 with hneg_k | hpos_k
  · -- Swap `P₀` and `Q₀`: the first nonzero coefficient of `Q₀ / P₀` is `-a k > 0`.
    have hswap : (∀ m, 1 ≤ m → m < k → smythQuotInt Q₀ P₀ m = 0) ∧
        smythQuotInt Q₀ P₀ k = -smythQuotInt P₀ Q₀ k := by
      have hprod : cprod (fun n => (smythQuotInt Q₀ P₀ n : ℂ))
          (fun n => (smythQuotInt P₀ Q₀ n : ℂ)) = polySeq 1 := by
        have hQ0_c : polySeq (Q₀.map (Int.castRingHom ℂ)) 0 ≠ 0 := by
          simp [polySeq, Polynomial.coeff_map, hQ0_c0]
        apply cprod_left_injective hQ0_c
        rw [cprod_polySeq_one_right, cprod_comm (polySeq (Q₀.map (Int.castRingHom ℂ))),
          cprod_assoc, smythQuotInt_spec P₀ Q₀ hQ0_c0, smythQuotInt_spec Q₀ P₀ hP0_c0]
      have hsub_zero : ∀ n < k, (fun n => (smythQuotInt Q₀ P₀ n : ℂ) - polySeq 1 n) n = 0 := by
        intro n hn
        induction n using Nat.strong_induction_on with
        | ind n _ =>
          rcases n with _ | n
          · simp [smythQuotInt_zero, hQ0_c0, polySeq]
          · have h1 := congrFun hprod (n + 1)
            simp only [cprod, polySeq, Polynomial.coeff_one, Nat.succ_ne_zero, ite_false] at h1
            rw [Finset.sum_range_succ, Nat.sub_self,
              show smythQuotInt P₀ Q₀ 0 = 1 by rw [smythQuotInt_zero, hP0_c0],
              Int.cast_one, mul_one] at h1
            have hrest : ∑ i ∈ Finset.range (n + 1),
                (smythQuotInt Q₀ P₀ i : ℂ) * (smythQuotInt P₀ Q₀ (n + 1 - i) : ℂ) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hi_lt : i < n + 1 := Finset.mem_range.mp hi
              have hsub_pos : 1 ≤ n + 1 - i := by omega
              have hsub_lt : n + 1 - i < k := by omega
              rw [hk_zero (n + 1 - i) hsub_pos hsub_lt]; simp
            rw [hrest, zero_add] at h1
            simp [h1, polySeq, Polynomial.coeff_one]
      have hzero_b : ∀ m, 1 ≤ m → m < k → smythQuotInt Q₀ P₀ m = 0 := fun m hm1 hmk => by
        have h1 := hsub_zero m hmk
        simp only [polySeq, Polynomial.coeff_one, show m ≠ 0 by omega, ite_false, sub_zero] at h1
        exact_mod_cast h1
      have hbk : smythQuotInt Q₀ P₀ k = -smythQuotInt P₀ Q₀ k := by
        have hsplit : ∑ i ∈ Finset.range k,
            (smythQuotInt Q₀ P₀ i : ℂ) * (smythQuotInt P₀ Q₀ (k - i) : ℂ) =
            (smythQuotInt Q₀ P₀ 0 : ℂ) * (smythQuotInt P₀ Q₀ k : ℂ) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i hi hi0
            have hi_lt : i < k := Finset.mem_range.mp hi
            rw [hzero_b i (by omega) hi_lt]; simp
          · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
        have h1' := congrFun hprod k
        simp only [cprod, polySeq, Polynomial.coeff_one, show k ≠ 0 by omega, ite_false] at h1'
        rw [Finset.sum_range_succ, Nat.sub_self, hsplit,
          show smythQuotInt P₀ Q₀ 0 = 1 by rw [smythQuotInt_zero, hP0_c0],
          show smythQuotInt Q₀ P₀ 0 = 1 by rw [smythQuotInt_zero, hQ0_c0]] at h1'
        have hC : (smythQuotInt Q₀ P₀ k : ℂ) = -(smythQuotInt P₀ Q₀ k : ℂ) := by
          simp only [Int.cast_one, one_mul, mul_one] at h1'
          exact eq_neg_of_add_eq_zero_right h1'
        exact_mod_cast hC
      exact ⟨hzero_b, hbk⟩
    rw [← hMQ0]
    exact smyth_core_bound hQ0_c0 hP0_c0 (fun z hz => (hnorm_PQ z hz).symm)
      hk_spec.1 hswap.1 (by omega)
  · rw [← hMP0]
    exact smyth_core_bound hP0_c0 hQ0_c0 hnorm_PQ hk_spec.1 hk_zero (by omega)

/-- Logarithmic form of univariate Smyth bound: `0.277 < Real.log (M P)`. -/
theorem smyth_univariate_log {P : ℤ[X]} (hP0 : P.coeff 0 ≠ 0)
    (hpos : P.reverse ≠ P) (hneg : P.reverse ≠ -P) :
    (277 : ℝ) / 1000 < Real.log (M P) := by
  have hsq := smyth_univariate_sq hP0 hpos hneg
  have hPne : P ≠ 0 := by intro h; rw [h, coeff_zero] at hP0; exact hP0 rfl
  have hMpos : 0 < M P := by
    unfold M
    have hne : P.map (Int.castRingHom ℂ) ≠ 0 := fun hz =>
      hPne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using hz))
    exact Polynomial.mahlerMeasure_pos_of_ne_zero hne
  have hexp_lt : Real.exp (554 / 1000 : ℝ) < 449 / 258 := by
    have hbd := Real.exp_bound (x := (554 / 1000 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hup := (abs_le.mp hbd).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hup
    norm_num at hup ⊢
    linarith only [hup]
  have hlog : Real.exp (2 * (277 / 1000 : ℝ)) < M P ^ 2 := by
    have : 2 * (277 / 1000 : ℝ) = 554 / 1000 := by norm_num
    rw [this]
    exact hexp_lt.trans_le hsq
  rw [show Real.exp (2 * (277 / 1000 : ℝ)) = Real.exp (277 / 1000 : ℝ) ^ 2 by
    rw [sq, ← Real.exp_add]; ring_nf] at hlog
  have hlt : Real.exp (277 / 1000 : ℝ) < M P := by
    nlinarith only [hlog, Real.exp_pos (277 / 1000 : ℝ), hMpos]
  rwa [← Real.lt_log_iff_exp_lt hMpos] at hlt

/-- Base-`M` linear independence: if `v ≠ 0` and every coordinate satisfies `|v_i| < M` (`M ≥ 2`),
then `∑ i, v_i * M ^ i ≠ 0`. -/
private lemma smyth_base_ne_zero {s : ℕ} {v : Manuscript.D23.Index s} (hv : v ≠ 0)
    {M : ℤ} (hM2 : 2 ≤ M) (hbd : ∀ i : Fin s, |(ofLex v i)| < M) :
    ∑ i : Fin s, ofLex v i * M ^ (i : ℕ) ≠ 0 := by
  intro hsum0
  have hex : ∃ i : Fin s, ofLex v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (ofLex.injective (funext hall))
  classical
  let S : Finset (Fin s) := Finset.univ.filter fun i => ofLex v i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ : Fin s := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₀_ne : ofLex v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_min : ∀ i : Fin s, i < i₀ → ofLex v i = 0 := fun i hilt => by
    by_contra hne
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (not_le_of_gt hilt) (Finset.min'_le S i hmem)
  have hMpow_dvd : M ^ ((i₀ : ℕ) + 1) ∣ ∑ i ∈ Finset.univ.erase i₀, ofLex v i * M ^ (i : ℕ) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hine with hlt | hgt
    · rw [hi₀_min i hlt, zero_mul]; exact dvd_zero _
    · have hle : (i₀ : ℕ) + 1 ≤ (i : ℕ) := hgt
      exact dvd_mul_of_dvd_right (pow_dvd_pow M hle) _
  have hsplit : ofLex v i₀ * M ^ (i₀ : ℕ) +
      ∑ i ∈ Finset.univ.erase i₀, ofLex v i * M ^ (i : ℕ) = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i : Fin s => ofLex v i * M ^ (i : ℕ)) (Finset.mem_univ i₀)]
    exact hsum0
  have hdvd_term : M ^ ((i₀ : ℕ) + 1) ∣ ofLex v i₀ * M ^ (i₀ : ℕ) := by
    have : ofLex v i₀ * M ^ (i₀ : ℕ) = -(∑ i ∈ Finset.univ.erase i₀, ofLex v i * M ^ (i : ℕ)) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [this]
    exact dvd_neg.mpr hMpow_dvd
  rw [pow_succ, mul_comm (M ^ (i₀ : ℕ)) M] at hdvd_term
  have hMpow_ne : M ^ (i₀ : ℕ) ≠ 0 := pow_ne_zero _ (by omega)
  have hMdvd : M ∣ ofLex v i₀ := (mul_dvd_mul_iff_right hMpow_ne).mp hdvd_term
  have hMdvd_abs : M ∣ |ofLex v i₀| := by
    rcases le_or_gt 0 (ofLex v i₀) with h | h
    · rw [abs_of_nonneg h]; exact hMdvd
    · rw [abs_of_neg h]; exact dvd_neg.mpr hMdvd
  have hle_abs : M ≤ |ofLex v i₀| := Int.le_of_dvd (abs_pos.mpr hi₀_ne) hMdvd_abs
  linarith [hbd i₀]

/-- Helper: coefficient of a finite sum in `AddMonoidAlgebra`. -/
private lemma smyth_coeff_finset_sum {ι G : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℤ G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff g + (∑ i ∈ s, f i).coeff g = _
    rw [ih]

/-- Multivariate Smyth lower bound (`First_Limit.tex`, line 112):
every nonzero multivariate integer Laurent polynomial `P` that is not reciprocal up to a unit
satisfies `449 / 258 ≤ exp(logMeasure P) ^ 2` and `0.277 < logMeasure P`. -/
theorem smyth_multivariate_sq {s : ℕ} {P : Manuscript.D23.Laurent (Manuscript.D23.Index s)}
    (hP : P ≠ 0)
    (hnonrec : ∀ (ε : ℤ) (v : Manuscript.D23.Index s), (ε = 1 ∨ ε = -1) →
      FirstLimit.Sparse.invert P ≠ AddMonoidAlgebra.single v ε * P) :
    (449 : ℝ) / 258 ≤ Real.exp (Manuscript.D23.logMeasure P) ^ 2 := by
  have hsupp_ne : P.coeff.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hP (by ext v; have := Finsupp.support_eq_empty.mp hemp; simp [this])
  let B : ℕ := 2 + 4 * P.coeff.support.sup fun v =>
    Finset.univ.sup fun i : Fin s => (ofLex v i).natAbs
  have hB_bound : ∀ v ∈ P.coeff.support, ∀ i : Fin s, 4 * |ofLex v i| + 2 ≤ (B : ℤ) := by
    intro v hv i
    have h1 : (ofLex v i).natAbs ≤ Finset.univ.sup fun j : Fin s => (ofLex v j).natAbs :=
      Finset.le_sup (f := fun j : Fin s => (ofLex v j).natAbs) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j : Fin s => (ofLex v j).natAbs) ≤
        P.coeff.support.sup fun w => Finset.univ.sup fun j : Fin s => (ofLex w j).natAbs :=
      Finset.le_sup (f := fun w => Finset.univ.sup fun j : Fin s => (ofLex w j).natAbs) hv
    have h3 : (ofLex v i).natAbs ≤
        P.coeff.support.sup fun w => Finset.univ.sup fun j : Fin s => (ofLex w j).natAbs :=
      h1.trans h2
    have habs : |ofLex v i| = ((ofLex v i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [habs]
    dsimp only [B]
    omega
  let N : ℕ → ℤ := fun k => ((B + k : ℕ) : ℤ)
  have hN_ge : ∀ k, (B : ℤ) ≤ N k := fun k => by dsimp only [N]; omega
  have hN_ge2 : ∀ k, 2 ≤ N k := fun k => by dsimp only [N, B]; omega
  let ψ : ℕ → (Manuscript.D23.Index s →+ ℤ) := fun k =>
    { toFun := fun v => ∑ i : Fin s, ofLex v i * (N k) ^ (i : ℕ)
      map_zero' := by
        change ∑ i : Fin s, (0 : ℤ) * (N k) ^ (i : ℕ) = 0
        simp
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (ofLex u i + ofLex v i) * N k ^ (i : ℕ) = _
        ring }
  have hav : ∀ v : Manuscript.D23.Index s, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0 := by
    intro v hv
    let K : ℕ := 1 + Finset.univ.sup fun i : Fin s => (ofLex v i).natAbs
    filter_upwards [eventually_ge_atTop K] with k hk
    refine smyth_base_ne_zero hv (hN_ge2 k) fun i => ?_
    have h1 : (ofLex v i).natAbs ≤ Finset.univ.sup fun j : Fin s => (ofLex v j).natAbs :=
      Finset.le_sup (f := fun j : Fin s => (ofLex v j).natAbs) (Finset.mem_univ i)
    have habs : |ofLex v i| = ((ofLex v i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [habs]
    dsimp only [N, K] at hk ⊢
    omega
  -- Pair-sum separation for every `k : ℕ`.
  have hpair_sep : ∀ k, ∀ u₁ ∈ P.coeff.support, ∀ u₂ ∈ P.coeff.support,
      ∀ v₁ ∈ P.coeff.support, ∀ v₂ ∈ P.coeff.support,
      ψ k (u₁ + u₂) = ψ k (v₁ + v₂) → u₁ + u₂ = v₁ + v₂ := by
    intro k u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    have hdiff_ne : (u₁ + u₂) - (v₁ + v₂) ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_0 : ψ k ((u₁ + u₂) - (v₁ + v₂)) = 0 := by rw [map_sub, heq, sub_self]
    refine smyth_base_ne_zero hdiff_ne (hN_ge2 k) (fun i => ?_) hdiff_0
    have h1 := hB_bound u₁ hu₁ i
    have h2 := hB_bound u₂ hu₂ i
    have h3 := hB_bound v₁ hv₁ i
    have h4 := hB_bound v₂ hv₂ i
    have hNk := hN_ge k
    change |ofLex u₁ i + ofLex u₂ i - (ofLex v₁ i + ofLex v₂ i)| < N k
    have htri : |ofLex u₁ i + ofLex u₂ i - (ofLex v₁ i + ofLex v₂ i)| ≤
        |ofLex u₁ i| + |ofLex u₂ i| + |ofLex v₁ i| + |ofLex v₂ i| := by
      rw [sub_eq_add_neg]
      have hA := abs_add_le (ofLex u₁ i + ofLex u₂ i) (-(ofLex v₁ i + ofLex v₂ i))
      rw [abs_neg] at hA
      have hB1 := abs_add_le (ofLex u₁ i) (ofLex u₂ i)
      have hB2 := abs_add_le (ofLex v₁ i) (ofLex v₂ i)
      linarith
    omega
  have hinj : ∀ k, Set.InjOn (ψ k) (P.coeff.support : Set (Manuscript.D23.Index s)) := by
    intro k u hu v hv heq
    have h1 : ψ k (u + u) = ψ k (v + v) := by rw [map_add, map_add, heq]
    have h2 := hpair_sep k u hu u hu v hv v hv h1
    apply ofLex.injective; ext i
    have hi := congrArg (fun w : Manuscript.D23.Index s => ofLex w i) h2
    change ofLex u i + ofLex u i = ofLex v i + ofLex v i at hi
    omega
  -- Shift `mapDomain (ψ k) P` to a polynomial `Q k : ℤ[X]` with `Q k .coeff 0 ≠ 0`.
  let m : ℕ → ℤ := fun k => (P.coeff.support.image (ψ k)).min' (hsupp_ne.image _)
  have hm_le : ∀ k, ∀ v ∈ P.coeff.support, m k ≤ ψ k v := fun k v hv =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
  have hm_mem : ∀ k, ∃ v ∈ P.coeff.support, ψ k v = m k := fun k => by
    have hmem := Finset.min'_mem (P.coeff.support.image (ψ k)) (hsupp_ne.image _)
    exact Finset.mem_image.mp hmem
  let Q : ℕ → ℤ[X] := fun k =>
    ∑ v ∈ P.coeff.support, C (P.coeff v) * X ^ (ψ k v - m k).toNat
  have hmatch : ∀ k, AddMonoidAlgebra.mapDomain (ψ k) P =
      Polynomial.toLaurent (Q k) * LaurentPolynomial.T (m k) := by
    intro k
    have hP_sum : P = ∑ v ∈ P.coeff.support, AddMonoidAlgebra.single v (P.coeff v) := by
      ext u
      rw [smyth_coeff_finset_sum]
      by_cases hu : u ∈ P.coeff.support
      · rw [Finset.sum_eq_single u]
        · simp [AddMonoidAlgebra.coeff_single]
        · intro v _ hvu
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right_iff.mpr fun h => absurd h.symm hvu]
        · intro h; exact absurd hu h
      · rw [Finsupp.notMem_support_iff.mp hu]
        symm
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvu : v ≠ u := fun h => hu (h ▸ hv)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun h => absurd h.symm hvu]
    conv_lhs => rw [hP_sum]
    change AddMonoidAlgebra.mapDomainRingHom ℤ (ψ k)
      (∑ v ∈ P.coeff.support, AddMonoidAlgebra.single v (P.coeff v)) = _
    rw [map_sum]
    dsimp only [Q]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    change AddMonoidAlgebra.mapDomain (ψ k) (AddMonoidAlgebra.single v (P.coeff v)) = _
    rw [AddMonoidAlgebra.mapDomain_single, _root_.map_mul, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
    have hnonneg : 0 ≤ ψ k v - m k := sub_nonneg.mpr (hm_le k v hv)
    have hcast : ((ψ k v - m k).toNat : ℤ) + m k = ψ k v := by
      rw [Int.toNat_of_nonneg hnonneg]; ring
    rw [hcast, ← LaurentPolynomial.single_eq_C_mul_T]
  have hQ0_ne : ∀ k, (Q k).coeff 0 ≠ 0 := by
    intro k
    obtain ⟨v₀, hv₀, hψ₀⟩ := hm_mem k
    have hcoeff0 : (Q k).coeff 0 =
        ∑ v ∈ P.coeff.support, (C (P.coeff v) * X ^ (ψ k v - m k).toNat).coeff 0 :=
      map_sum (Polynomial.lcoeff ℤ 0) _ _
    rw [hcoeff0, Finset.sum_eq_single v₀]
    · rw [hψ₀, sub_self, Int.toNat_zero, pow_zero, mul_one, Polynomial.coeff_C_zero]
      exact Finsupp.mem_support_iff.mp hv₀
    · intro v hv hvv0
      have hne : ψ k v ≠ m k := fun h => hvv0 (hinj k hv hv₀ (h.trans hψ₀.symm))
      have hpos : 0 < ψ k v - m k := lt_of_le_of_ne (sub_nonneg.mpr (hm_le k v hv)) (sub_ne_zero.mpr hne).symm
      have htoNat : (ψ k v - m k).toNat ≠ 0 := by omega
      simp [htoNat.symm]
    · intro h; exact absurd hv₀ h
  -- Nonreciprocity of `Q k` for every `k : ℕ`.
  have hQ_nonrec : ∀ k, (Q k).reverse ≠ Q k ∧ (Q k).reverse ≠ -Q k := by
    intro k
    have hnot_eps : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → (Q k).reverse ≠ C ε * Q k := by
      intro ε hε hrev_eq
      -- Translate `(Q k).reverse = C ε * Q k` into Laurent identity for `mapDomain (ψ k) (invert P)`.
      have hmap_inv : AddMonoidAlgebra.mapDomain (ψ k) (FirstLimit.Sparse.invert P) =
          FirstLimit.Sparse.invert (AddMonoidAlgebra.mapDomain (ψ k) P) := by
        let f := ψ k
        have he : f.comp (-AddMonoidHom.id _) = (-AddMonoidHom.id _).comp f := by ext; simp
        have h := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) f (-AddMonoidHom.id _)
        rw [he, AddMonoidAlgebra.mapDomainRingHom_comp] at h
        exact (DFunLike.congr_fun h P).symm
      set d := (Q k).natDegree
      set sft : ℤ := -(d : ℤ) - 2 * m k
      have hlaur_eq : AddMonoidAlgebra.mapDomain (ψ k) (FirstLimit.Sparse.invert P) =
          AddMonoidAlgebra.single sft ε * AddMonoidAlgebra.mapDomain (ψ k) P := by
        rw [hmap_inv, hmatch k, _root_.map_mul]
        have hinv_T : FirstLimit.Sparse.invert (LaurentPolynomial.T (m k)) =
            LaurentPolynomial.T (-m k) := by
          change AddMonoidAlgebra.mapDomain (fun z : ℤ => -z)
            (AddMonoidAlgebra.single (m k) (1 : ℤ)) = _
          rw [AddMonoidAlgebra.mapDomain_single]; rfl
        have hrev_L := FirstLimit.Sparse.reverse_laurent (Q k)
        have hrev_Q : Polynomial.toLaurent (Q k).reverse =
            LaurentPolynomial.C ε * Polynomial.toLaurent (Q k) := by
          rw [hrev_eq, _root_.map_mul, Polynomial.toLaurent_C]
        have hinv_Q : FirstLimit.Sparse.invert (Polynomial.toLaurent (Q k)) =
            LaurentPolynomial.C ε * Polynomial.toLaurent (Q k) * LaurentPolynomial.T (-(d : ℤ)) := by
          have hm1 := congrArg (· * LaurentPolynomial.T (-(d : ℤ))) hrev_L
          rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
            mul_one, hrev_Q] at hm1
          exact hm1.symm
        rw [hinv_T, hinv_Q]
        rw [LaurentPolynomial.single_eq_C_mul_T]
        have hTcomb : (LaurentPolynomial.T (-(d : ℤ)) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-m k) =
            LaurentPolynomial.T sft * LaurentPolynomial.T (m k) := by
          rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
          congr 1; dsimp only [sft]; ring
        calc LaurentPolynomial.C ε * Polynomial.toLaurent (Q k) * LaurentPolynomial.T (-(d : ℤ)) *
              LaurentPolynomial.T (-m k)
            = LaurentPolynomial.C ε * Polynomial.toLaurent (Q k) *
                (LaurentPolynomial.T (-(d : ℤ)) * LaurentPolynomial.T (-m k)) := by ring
          _ = LaurentPolynomial.C ε * Polynomial.toLaurent (Q k) *
                (LaurentPolynomial.T sft * LaurentPolynomial.T (m k)) := by rw [hTcomb]
          _ = LaurentPolynomial.C ε * LaurentPolynomial.T sft *
                (Polynomial.toLaurent (Q k) * LaurentPolynomial.T (m k)) := by ring
      -- Helper: coefficients of `invert P`, `mapDomain (ψ k) P`, and `mapDomain (ψ k) (invert P)`.
      have hP_sum_all : P = ∑ v ∈ P.coeff.support, AddMonoidAlgebra.single v (P.coeff v) := by
        ext u
        rw [smyth_coeff_finset_sum]
        by_cases hu : u ∈ P.coeff.support
        · rw [Finset.sum_eq_single u]
          · simp [AddMonoidAlgebra.coeff_single]
          · intro v _ hvu
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
              ite_eq_right_iff.mpr fun h => absurd h.symm hvu]
          · intro h; exact absurd hu h
        · rw [Finsupp.notMem_support_iff.mp hu]
          symm
          refine Finset.sum_eq_zero fun v hv => ?_
          have hvu : v ≠ u := fun h => hu (h ▸ hv)
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right_iff.mpr fun h => absurd h.symm hvu]
      have hinv_coeff : ∀ w : Manuscript.D23.Index s,
          (FirstLimit.Sparse.invert P).coeff w = P.coeff (-w) := fun w => by
        conv_lhs => rw [hP_sum_all]
        rw [map_sum, smyth_coeff_finset_sum]
        have hsingle : ∀ v : Manuscript.D23.Index s,
            (FirstLimit.Sparse.invert (AddMonoidAlgebra.single v (P.coeff v))).coeff w =
              if w = -v then P.coeff v else 0 := fun v => by
          change (AddMonoidAlgebra.mapDomain (fun u : Manuscript.D23.Index s => -u)
            (AddMonoidAlgebra.single v (P.coeff v))).coeff w = _
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        simp_rw [hsingle]
        by_cases hw : -w ∈ P.coeff.support
        · rw [Finset.sum_eq_single (-w)]
          · simp
          · intro v _ hvw
            exact ite_eq_right_iff.mpr fun h => absurd (by rw [h, neg_neg]) hvw
          · intro h; exact absurd hw h
        · rw [Finsupp.notMem_support_iff.mp hw]
          refine Finset.sum_eq_zero fun v hv => ?_
          exact ite_eq_right_iff.mpr fun h => absurd (by rw [h, neg_neg]; exact hv) hw
      have hcoeff_map_val : ∀ v ∈ P.coeff.support,
          (AddMonoidAlgebra.mapDomain (ψ k) P).coeff (ψ k v) = P.coeff v := fun v hv => by
        conv_lhs => rw [hP_sum_all]
        change (AddMonoidAlgebra.mapDomainRingHom ℤ (ψ k)
          (∑ u ∈ P.coeff.support, AddMonoidAlgebra.single u (P.coeff u))).coeff (ψ k v) = _
        rw [map_sum, smyth_coeff_finset_sum]
        rw [Finset.sum_eq_single v]
        · change (AddMonoidAlgebra.mapDomain (ψ k) (AddMonoidAlgebra.single v (P.coeff v))).coeff (ψ k v) = _
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          simp
        · intro u hu huv
          change (AddMonoidAlgebra.mapDomain (ψ k) (AddMonoidAlgebra.single u (P.coeff u))).coeff (ψ k v) = 0
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          exact ite_eq_right_iff.mpr fun h => absurd (hinj k hu hv h.symm) huv
        · intro h; exact absurd hv h
      have hcoeff_map_inv : ∀ u ∈ P.coeff.support,
          (AddMonoidAlgebra.mapDomain (ψ k) (FirstLimit.Sparse.invert P)).coeff (-(ψ k u)) =
            P.coeff u := fun u hu => by
        conv_lhs => rw [hP_sum_all]
        change (AddMonoidAlgebra.mapDomainRingHom ℤ (ψ k)
          (FirstLimit.Sparse.invert
            (∑ v ∈ P.coeff.support, AddMonoidAlgebra.single v (P.coeff v)))).coeff (-(ψ k u)) = _
        rw [map_sum, map_sum, smyth_coeff_finset_sum]
        have hterm : ∀ v : Manuscript.D23.Index s,
            (AddMonoidAlgebra.mapDomainRingHom ℤ (ψ k)
              (FirstLimit.Sparse.invert (AddMonoidAlgebra.single v (P.coeff v)))).coeff (-(ψ k u)) =
              if -(ψ k u) = -(ψ k v) then P.coeff v else 0 := fun v => by
          change (AddMonoidAlgebra.mapDomain (ψ k)
            (AddMonoidAlgebra.mapDomain (fun w : Manuscript.D23.Index s => -w)
              (AddMonoidAlgebra.single v (P.coeff v)))).coeff (-(ψ k u)) = _
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, map_neg]
        simp_rw [hterm]
        rw [Finset.sum_eq_single u]
        · simp
        · intro v hv hvu
          exact ite_eq_right_iff.mpr fun h => absurd (hinj k hv hu (neg_inj.mp h.symm)) hvu
        · intro h; exact absurd hu h
      have hcoeff_rhs : ∀ z : ℤ,
          (AddMonoidAlgebra.single sft ε * AddMonoidAlgebra.mapDomain (ψ k) P).coeff z =
            ε * (AddMonoidAlgebra.mapDomain (ψ k) P).coeff (z - sft) := fun z => by
        generalize AddMonoidAlgebra.mapDomain (ψ k) P = R
        induction R using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq =>
          rw [mul_add]
          change (AddMonoidAlgebra.single sft ε * p).coeff z +
            (AddMonoidAlgebra.single sft ε * q).coeff z = _
          rw [hp, hq]; change _ = ε * (p.coeff (z - sft) + q.coeff (z - sft)); ring
        | single a b =>
          rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
          have hiff : z = sft + a ↔ z - sft = a := by omega
          by_cases h : z = sft + a
          · rw [ite_eq_left_iff.mpr fun hc => absurd h hc,
              ite_eq_left_iff.mpr fun hc => absurd (hiff.mp h) hc]
          · rw [ite_eq_right_iff.mpr fun hc => absurd hc h,
              ite_eq_right_iff.mpr fun hc => absurd (hiff.mpr hc) h, mul_zero]
      -- Pick a base element `u₀ ∈ P.coeff.support` to find the shift vector `w₀`.
      obtain ⟨u₀, hu₀⟩ := hsupp_ne
      have hnz₀ : (AddMonoidAlgebra.mapDomain (ψ k) P).coeff (-(ψ k u₀) - sft) ≠ 0 := by
        have h1 := congrArg (fun R : LaurentPolynomial ℤ => R.coeff (-(ψ k u₀))) hlaur_eq
        rw [hcoeff_map_inv u₀ hu₀, hcoeff_rhs] at h1
        intro hz
        rw [hz, mul_zero] at h1
        exact Finsupp.mem_support_iff.mp hu₀ h1
      have hex_v₀ : ∃ v₀ ∈ P.coeff.support, ψ k v₀ = -(ψ k u₀) - sft := by
        have hmem : -(ψ k u₀) - sft ∈ (Finsupp.mapDomain (ψ k) P.coeff).support :=
          Finsupp.mem_support_iff.mpr hnz₀
        have hsub := Finsupp.mapDomain_support hmem
        exact Finset.mem_image.mp hsub
      obtain ⟨v₀, hv₀, hv₀_eq⟩ := hex_v₀
      have hsft_eq : sft = -(ψ k (u₀ + v₀)) := by rw [map_add]; omega
      -- Deduce `invert P = single (-u₀ - v₀) ε * P`, contradicting `hnonrec`.
      refine hnonrec ε (-(u₀ + v₀)) hε ?_
      ext w
      have hsingle_mul : (AddMonoidAlgebra.single (-(u₀ + v₀)) ε * P).coeff w =
          ε * P.coeff (w + (u₀ + v₀)) := by
        generalize P = R
        induction R using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq =>
          rw [mul_add]
          change (AddMonoidAlgebra.single (-(u₀ + v₀)) ε * p).coeff w +
            (AddMonoidAlgebra.single (-(u₀ + v₀)) ε * q).coeff w = _
          rw [hp, hq]
          change _ = ε * (p.coeff (w + (u₀ + v₀)) + q.coeff (w + (u₀ + v₀))); ring
        | single a b =>
          rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
          have hiff : w = -(u₀ + v₀) + a ↔ w + (u₀ + v₀) = a :=
            ⟨fun h => by rw [h]; abel, fun h => by rw [← h]; abel⟩
          by_cases h : w = -(u₀ + v₀) + a
          · rw [ite_eq_left_iff.mpr fun hc => absurd h hc,
              ite_eq_left_iff.mpr fun hc => absurd (hiff.mp h) hc]
          · rw [ite_eq_right_iff.mpr fun hc => absurd hc h,
              ite_eq_right_iff.mpr fun hc => absurd (hiff.mpr hc) h, mul_zero]
      rw [hinv_coeff, hsingle_mul]
      by_cases hw : -w ∈ P.coeff.support
      · have h1 := congrArg (fun R : LaurentPolynomial ℤ => R.coeff (-(ψ k (-w)))) hlaur_eq
        rw [hcoeff_map_inv (-w) hw, hcoeff_rhs] at h1
        have hnz : (AddMonoidAlgebra.mapDomain (ψ k) P).coeff (-(ψ k (-w)) - sft) ≠ 0 := by
          intro hz; rw [hz, mul_zero] at h1; exact Finsupp.mem_support_iff.mp hw h1
        have hmem : -(ψ k (-w)) - sft ∈ (Finsupp.mapDomain (ψ k) P.coeff).support :=
          Finsupp.mem_support_iff.mpr hnz
        obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
        have hsum_eq : ψ k (-w + v) = ψ k (u₀ + v₀) := by
          rw [map_add]; linarith [hv_eq, hsft_eq]
        have hvec_eq : -w + v = u₀ + v₀ := hpair_sep k (-w) hw v hv u₀ hu₀ v₀ hv₀ hsum_eq
        have hv_is : v = w + (u₀ + v₀) := by rw [← hvec_eq]; abel
        rw [← hv_eq, hcoeff_map_val v hv, hv_is] at h1
        exact h1
      · have hP0_w : P.coeff (-w) = 0 := Finsupp.notMem_support_iff.mp hw
        rw [hP0_w]
        by_cases hw2 : w + (u₀ + v₀) ∈ P.coeff.support
        · exfalso
          have h1 := congrArg (fun R : LaurentPolynomial ℤ => R.coeff (ψ k w)) hlaur_eq
          rw [hcoeff_rhs] at h1
          have harg : ψ k w - sft = ψ k (w + (u₀ + v₀)) := by
            rw [map_add, hsft_eq]; ring
          rw [harg, hcoeff_map_val (w + (u₀ + v₀)) hw2] at h1
          have hrhs_ne : ε * P.coeff (w + (u₀ + v₀)) ≠ 0 :=
            mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (Finsupp.mem_support_iff.mp hw2)
          rw [← h1] at hrhs_ne
          have hmem : ψ k w ∈ (Finsupp.mapDomain (ψ k) (FirstLimit.Sparse.invert P).coeff).support :=
            Finsupp.mem_support_iff.mpr hrhs_ne
          obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
          have hnegu : -u ∈ P.coeff.support := by
            rw [Finsupp.mem_support_iff] at hu ⊢; rwa [hinv_coeff] at hu
          have hsum_eq : ψ k (-u + (w + (u₀ + v₀))) = ψ k (u₀ + v₀) := by
            rw [map_add, map_neg, map_add, hu_eq]; ring
          have hvec := hpair_sep k (-u) hnegu (w + (u₀ + v₀)) hw2 u₀ hu₀ v₀ hv₀ hsum_eq
          have hu_eq_w : -u = -w := by
            calc -u = (-u + (w + (u₀ + v₀))) - (u₀ + v₀) - w := by abel
              _ = (u₀ + v₀) - (u₀ + v₀) - w := by rw [hvec]
              _ = -w := by abel
          exact hw (hu_eq_w ▸ hnegu)
        · rw [Finsupp.notMem_support_iff.mp hw2, mul_zero]
    exact ⟨by simpa using hnot_eps 1 (Or.inl rfl), by simpa using hnot_eps (-1) (Or.inr rfl)⟩
  -- Apply `smyth_univariate_sq` for every `k` and pass to the limit via `boyd_lawton_poly`.
  have hlim := Manuscript.D26.boyd_lawton_poly hP hav (Eventually.of_forall hmatch)
  have hlim_sq : Tendsto (fun k => M (Q k) ^ 2) atTop
      (𝓝 (Real.exp (Manuscript.D23.logMeasure P) ^ 2)) := hlim.pow 2
  exact ge_of_tendsto hlim_sq (Eventually.of_forall fun k =>
    smyth_univariate_sq (hQ0_ne k) (hQ_nonrec k).1 (hQ_nonrec k).2)

/-- Logarithmic form of multivariate Smyth bound: `0.277 < logMeasure P`. -/
theorem smyth_multivariate_log {s : ℕ} {P : Manuscript.D23.Laurent (Manuscript.D23.Index s)}
    (hP : P ≠ 0)
    (hnonrec : ∀ (ε : ℤ) (v : Manuscript.D23.Index s), (ε = 1 ∨ ε = -1) →
      FirstLimit.Sparse.invert P ≠ AddMonoidAlgebra.single v ε * P) :
    (277 : ℝ) / 1000 < Manuscript.D23.logMeasure P := by
  have hsq := smyth_multivariate_sq hP hnonrec
  have hexp_lt : Real.exp (554 / 1000 : ℝ) < 449 / 258 := by
    have hbd := Real.exp_bound (x := (554 / 1000 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hup := (abs_le.mp hbd).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hup
    norm_num at hup ⊢
    linarith only [hup]
  have hlog : Real.exp (2 * (277 / 1000 : ℝ)) < Real.exp (Manuscript.D23.logMeasure P) ^ 2 := by
    have : 2 * (277 / 1000 : ℝ) = 554 / 1000 := by norm_num
    rw [this]
    exact hexp_lt.trans_le hsq
  rw [show Real.exp (Manuscript.D23.logMeasure P) ^ 2 =
      Real.exp (2 * Manuscript.D23.logMeasure P) by
    rw [sq, ← Real.exp_add]; ring_nf] at hlog
  have h2 := Real.exp_lt_exp.mp hlog
  linarith only [h2]

end FirstLimit
