module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Boyd.Specialization.BoydLawton
public import Boyd.Statement

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open Polynomial Complex MeasureTheory Filter Topology UnitAddTorus

namespace FirstLimit

/-!
# Blaschke Reflection, Wiener Algebra, and Coefficient Contraction Bounds

Provides:
- `cprod`, `polySeq`, `geomSeq`, `evalSeries` on absolutely summable power series,
- `parseval_absSeries` and `parseval_contraction` on `UnitAddCircle`,
- `wiener_coeff_bound` (`‖a k‖ ≤ H - ‖a 0‖ ^ 2 / H`) and
  `schwarz_pick_second_coeff_norm` (`‖ϕ₂‖ ≤ 1 - ‖ϕ₁‖ ^ 2`),
- `reflectPoly` and `blaschke_pair` producing bounded series `f, g` with
  `W * f = W(0) * F`, `W * g = W(0) * G`, `‖f‖ = ‖g‖ = M(F)` on `‖z‖ = 1`.
-/

/-- Cauchy product of formal power series `ℕ → ℂ`. -/
def cprod (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- Coefficient sequence of a complex polynomial. -/
def polySeq (P : ℂ[X]) (n : ℕ) : ℂ := P.coeff n

/-- Geometric sequence `w ^ n`. -/
def geomSeq (w : ℂ) (n : ℕ) : ℂ := w ^ n

/-- Evaluation of a power series at `z : ℂ`. -/
def evalSeries (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, a n * z ^ n

lemma cprod_comm (a b : ℕ → ℂ) : cprod a b = cprod b a := by
  ext n
  unfold cprod
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub, hsub2, mul_comm]

lemma cprod_assoc (a b c : ℕ → ℂ) : cprod (cprod a b) c = cprod a (cprod b c) := by
  ext n
  simp only [cprod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hj : j₁ = j₂ := congrArg Sigma.fst heq
    subst hj
    have hi : i₁ - j₁ = i₂ - j₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hi' : i₁ = i₂ := by omega
    subst hi'
    rfl
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨j + k, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Nat.add_sub_cancel_left]
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : n - j - (i - j) = n - i := by omega
    rw [h1, mul_assoc]

lemma cprod_polySeq_mul (P Q : ℂ[X]) : cprod (polySeq P) (polySeq Q) = polySeq (P * Q) := by
  ext n
  simp only [cprod, polySeq, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]

lemma cprod_polySeq_one_left (a : ℕ → ℂ) : cprod (polySeq 1) a = a := by
  ext n
  unfold cprod polySeq
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [Polynomial.coeff_one, hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

lemma cprod_polySeq_one_right (a : ℕ → ℂ) : cprod a (polySeq 1) = a := by
  rw [cprod_comm, cprod_polySeq_one_left]

lemma cprod_const_mul (c : ℂ) (a b : ℕ → ℂ) :
    cprod (fun n => c * a n) b = fun n => c * cprod a b n := by
  ext n
  simp only [cprod, Finset.mul_sum, mul_assoc]

lemma cprod_add_right (a b c : ℕ → ℂ) :
    cprod a (fun n => b n + c n) = fun n => cprod a b n + cprod a c n := by
  ext n
  simp only [cprod, mul_add, Finset.sum_add_distrib]

lemma cprod_sub_right (a b c : ℕ → ℂ) :
    cprod a (fun n => b n - c n) = fun n => cprod a b n - cprod a c n := by
  ext n
  simp only [cprod, mul_sub, Finset.sum_sub_distrib]

lemma cprod_conj (a b : ℕ → ℂ) :
    cprod (fun n => starRingEnd ℂ (a n)) (fun n => starRingEnd ℂ (b n)) =
      fun n => starRingEnd ℂ (cprod a b n) := by
  ext n
  simp only [cprod, map_sum, map_mul]

lemma cprod_zero_at_zero (a b : ℕ → ℂ) : cprod a b 0 = a 0 * b 0 := by
  simp [cprod]

/-- If `a 0 ≠ 0`, then Cauchy multiplication by `a` is injective on `ℕ → ℂ`. -/
lemma cprod_left_injective {a : ℕ → ℂ} (ha0 : a 0 ≠ 0) :
    Function.Injective (cprod a) := by
  intro b₁ b₂ h
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrFun h n
    simp only [cprod] at hn
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hn
    have hrest : ∑ k ∈ Finset.range n, a (k + 1) * b₁ (n - (k + 1)) =
        ∑ k ∈ Finset.range n, a (k + 1) * b₂ (n - (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : n - (k + 1) < n := by
        have := Finset.mem_range.mp hk
        omega
      rw [ih _ hlt]
    rw [hrest, Nat.sub_zero] at hn
    exact mul_left_cancel₀ ha0 (add_left_cancel hn)

/-- If `cprod a b = c` with `a 0 ≠ 0` and `c n = 0` for `n < j`, then `b n = 0` for `n < j`
and `a 0 * b j = c j`. -/
lemma cprod_first_coeff {a b c : ℕ → ℂ} (ha0 : a 0 ≠ 0) (hab : cprod a b = c)
    {j : ℕ} (hzero : ∀ n < j, c n = 0) :
    (∀ n < j, b n = 0) ∧ a 0 * b j = c j := by
  have hlt : ∀ n < j, b n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnj
      have hn := congrFun hab n
      rw [hzero n hnj] at hn
      simp only [cprod] at hn
      rw [Finset.sum_range_succ', Nat.sub_zero] at hn
      have hsum0 : ∑ k ∈ Finset.range n, a (k + 1) * b (n - (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h1 : n - (k + 1) < n := by have := Finset.mem_range.mp hk; omega
        rw [ih _ h1 (h1.trans hnj), mul_zero]
      rw [hsum0, zero_add] at hn
      exact (mul_eq_zero.mp hn).resolve_left ha0
  refine ⟨hlt, ?_⟩
  have hj := congrFun hab j
  simp only [cprod] at hj
  rw [Finset.sum_range_succ', Nat.sub_zero] at hj
  have hsum0 : ∑ k ∈ Finset.range j, a (k + 1) * b (j - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have h1 : j - (k + 1) < j := by have := Finset.mem_range.mp hk; omega
    rw [hlt _ h1, mul_zero]
  rw [hsum0, zero_add] at hj
  exact hj

lemma cprod_one_sub_geomSeq (w : ℂ) :
    cprod (polySeq (1 - C w * X)) (geomSeq w) = polySeq 1 := by
  ext n
  rcases n with _ | n
  · simp [cprod, polySeq, geomSeq]
  · simp only [cprod, polySeq, geomSeq]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range n,
        (1 - C w * X).coeff (k + 1 + 1) * w ^ (n + 1 - (k + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hc : (1 - C w * X).coeff (k + 2) = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        simp
      rw [hc, zero_mul]
    rw [htail, zero_add]
    have hc0 : (1 - C w * X).coeff 0 = 1 := by simp
    have hc1 : (1 - C w * X).coeff 1 = -w := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
      simp
    rw [hc0, hc1, Nat.sub_zero, Nat.add_sub_cancel]
    have h1 : (1 : ℂ[X]).coeff (n + 1) = 0 := by simp [Polynomial.coeff_one]
    rw [h1]
    ring

lemma summable_polySeq (P : ℂ[X]) : Summable (fun n => ‖polySeq P n‖) := by
  refine summable_of_ne_finset_zero (s := P.support) fun n hn => ?_
  have hc : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
  simp [polySeq, hc]

lemma evalSeries_polySeq (P : ℂ[X]) (z : ℂ) : evalSeries (polySeq P) z = P.eval z := by
  unfold evalSeries polySeq
  rw [tsum_eq_sum (s := P.support)]
  · rw [Polynomial.eval_eq_sum]
    rfl
  · intro n hn
    have hc : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp [hc]

lemma summable_geomSeq {w : ℂ} (hw : ‖w‖ < 1) : Summable (fun n => ‖geomSeq w n‖) := by
  simp only [geomSeq, norm_pow]
  exact summable_geometric_of_lt_one (norm_nonneg w) hw

lemma summable_cprod {a b : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    (hb : Summable (fun n => ‖b n‖)) : Summable (fun n => ‖cprod a b n‖) := by
  have hmul : Summable (fun n => ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖) := by
    refine summable_of_sum_le (c := (∑' k, ‖a k‖) * (∑' j, ‖b j‖))
      (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun s => ?_
    let N := s.sup id
    have hsub : ∀ n ∈ s, n ≤ N := fun n hn => Finset.le_sup (f := id) hn
    let S := s.sigma fun n => Finset.range (n + 1)
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
    have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨n₁, k₁⟩ h₁ ⟨n₂, k₂⟩ h₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      have hp := Prod.mk.inj heq
      dsimp only [φ] at hp
      have hk : k₁ = k₂ := hp.1
      have hn : n₁ = n₂ := by omega
      subst hk; subst hn; rfl
    have himg : S.image φ ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
      intro q hq
      obtain ⟨⟨n, k⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hmem
      have hnN : n ≤ N := hsub n hmem.1
      simp only [φ, Finset.mem_product, Finset.mem_range]
      omega
    have h1 : ∑ n ∈ s, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ ≤
        (∑ k ∈ Finset.range (N + 1), ‖a k‖) * (∑ j ∈ Finset.range (N + 1), ‖b j‖) := by
      calc ∑ n ∈ s, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖
          = ∑ p ∈ S, ‖a (φ p).1‖ * ‖b (φ p).2‖ := Finset.sum_sigma' s _ _
        _ = ∑ q ∈ S.image φ, ‖a q.1‖ * ‖b q.2‖ :=
            (Finset.sum_image (f := fun q : ℕ × ℕ => ‖a q.1‖ * ‖b q.2‖)
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖a q.1‖ * ‖b q.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        _ = (∑ k ∈ Finset.range (N + 1), ‖a k‖) * (∑ j ∈ Finset.range (N + 1), ‖b j‖) := by
            rw [Finset.sum_product]
            dsimp only
            rw [← Finset.sum_mul_sum]
    exact h1.trans (mul_le_mul (ha.sum_le_tsum _ fun _ _ => norm_nonneg _)
      (hb.sum_le_tsum _ fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmul
  calc ‖cprod a b n‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖a k * b (n - k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ := by
          refine Finset.sum_congr rfl fun k _ => norm_mul _ _

lemma summable_term_of_norm_le_one {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable (fun n => ‖a n * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma evalSeries_cprod {a b : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    (hb : Summable (fun n => ‖b n‖)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    evalSeries (cprod a b) z = evalSeries a z * evalSeries b z := by
  unfold evalSeries
  have haz := summable_term_of_norm_le_one ha hz
  have hbz := summable_term_of_norm_le_one hb hz
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm haz hbz]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a i * z ^ i) * (b j * z ^ j))]
  rw [cprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  calc a k * b (n - k) * z ^ n
      = a k * b (n - k) * (z ^ k * z ^ (n - k)) := by rw [hexp]
    _ = (a k * z ^ k) * (b (n - k) * z ^ (n - k)) := by ring

lemma continuousOn_evalSeries {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    ContinuousOn (evalSeries a) {z : ℂ | ‖z‖ ≤ 1} := by
  have h : Continuous (fun z : {z : ℂ // ‖z‖ ≤ 1} => ∑' n, a n * (z : ℂ) ^ n) := by
    refine continuous_tsum (fun n => by fun_prop) ha fun n z => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) z.2)
  exact continuousOn_iff_continuous_domRestrict.mpr h

/-- Helper: `(AddCircle.toCircle t : ℂ) ^ m = (AddCircle.fourier m t : ℂ)`. -/
private lemma blaschke_toCircle_zpow_eq_fourier (t : UnitAddCircle) (m : ℤ) :
    ((AddCircle.toCircle t : ℂ) ^ m) = (AddCircle.fourier m t : ℂ) := by
  rw [AddCircle.fourier_apply]
  induction m using Int.induction_on with
  | zero => simp [AddCircle.toCircle_zero]
  | succ k ih =>
    rw [zpow_add_one₀ (by intro h0; have := Circle.norm_coe (AddCircle.toCircle t); rw [h0, norm_zero] at this; norm_num at this),
      ih, add_smul, one_smul, AddCircle.toCircle_add, Circle.coe_mul]
  | pred k ih =>
    have hne : (AddCircle.toCircle t : ℂ) ≠ 0 := by
      intro h0; have := Circle.norm_coe (AddCircle.toCircle t); rw [h0, norm_zero] at this; norm_num at this
    rw [zpow_sub_one₀ hne, ih, sub_smul, one_smul, sub_eq_add_neg, AddCircle.toCircle_add,
      Circle.coe_mul, AddCircle.toCircle_neg]
    have hinv : ((AddCircle.toCircle t)⁻¹ : Circle) = (AddCircle.toCircle t : ℂ)⁻¹ := by
      have hmul : (AddCircle.toCircle t : ℂ) * ((AddCircle.toCircle t)⁻¹ : Circle) = 1 := by
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
    rw [hinv]

/-- Parseval identity on `UnitAddCircle` for absolutely summable power series. -/
theorem parseval_absSeries {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    (∑' n, ‖a n‖ ^ 2) =
      ∫ t : UnitAddCircle, ‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 := by
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖a p.1‖ * ‖a p.2‖) :=
    Summable.mul_of_nonneg ha ha (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfun_eq : ∀ t : UnitAddCircle,
      ((‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ,
          a p.1 * starRingEnd ℂ (a p.2) * (AddCircle.fourier ((p.1 : ℤ) - (p.2 : ℤ)) t : ℂ) := by
    intro t
    have hz : ‖(AddCircle.toCircle t : ℂ)‖ = 1 := Circle.norm_coe _
    have hne : (AddCircle.toCircle t : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have h1 := summable_term_of_norm_le_one ha hz.le
    have h2 : Summable (fun n => ‖starRingEnd ℂ (a n * (AddCircle.toCircle t : ℂ) ^ n)‖) := by
      simpa only [RCLike.norm_conj] using h1
    have hsq : ((‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 : ℝ) : ℂ) =
        evalSeries a (AddCircle.toCircle t) *
          starRingEnd ℂ (evalSeries a (AddCircle.toCircle t)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq]
    unfold evalSeries
    have hconj_tsum : starRingEnd ℂ (∑' n, a n * (AddCircle.toCircle t : ℂ) ^ n) =
        ∑' n, starRingEnd ℂ (a n * (AddCircle.toCircle t : ℂ) ^ n) :=
      Complex.conj_tsum (f := fun n => a n * (AddCircle.toCircle t : ℂ) ^ n)
    rw [hconj_tsum, tsum_mul_tsum_of_summable_norm h1 h2]
    refine tsum_congr fun p => ?_
    rw [map_mul, map_pow, ← blaschke_toCircle_zpow_eq_fourier]
    have hconj_z : starRingEnd ℂ (AddCircle.toCircle t : ℂ) = (AddCircle.toCircle t : ℂ)⁻¹ := by
      have hmul : (AddCircle.toCircle t : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
      exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
    rw [hconj_z, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      mul_mul_mul_comm, ← zpow_add₀ hne, sub_eq_add_neg]
  have hterm_int : ∀ p : ℕ × ℕ,
      Integrable (fun t : UnitAddCircle =>
        a p.1 * starRingEnd ℂ (a p.2) *
          (AddCircle.fourier ((p.1 : ℤ) - (p.2 : ℤ)) t : ℂ)) := by
    intro p
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (AddCircle.fourier _).continuous
  have hint_norm : Summable (fun p : ℕ × ℕ =>
      ∫ t : UnitAddCircle,
        ‖a p.1 * starRingEnd ℂ (a p.2) *
          (AddCircle.fourier ((p.1 : ℤ) - (p.2 : ℤ)) t : ℂ)‖) := by
    refine Summable.congr hprod_norm fun p => ?_
    have hconst : ∀ t : UnitAddCircle,
        ‖a p.1 * starRingEnd ℂ (a p.2) *
          (AddCircle.fourier ((p.1 : ℤ) - (p.2 : ℤ)) t : ℂ)‖ = ‖a p.1‖ * ‖a p.2‖ := by
      intro t
      rw [norm_mul, norm_mul, RCLike.norm_conj, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    simp_rw [hconst]
    rw [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hint_norm
  have heval_each : ∀ p : ℕ × ℕ,
      (∫ t : UnitAddCircle,
        a p.1 * starRingEnd ℂ (a p.2) *
          (AddCircle.fourier ((p.1 : ℤ) - (p.2 : ℤ)) t : ℂ)) =
        if p.1 = p.2 then ((‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro p
    rw [integral_const_mul]
    by_cases heq : p.1 = p.2
    · rw [ite_eq_left_iff.mpr (fun h => absurd heq h), heq, sub_self]
      have hf0 : ∀ t : UnitAddCircle, (AddCircle.fourier (0 : ℤ) t : ℂ) = 1 := fun t => by
        rw [AddCircle.fourier_apply, zero_smul, AddCircle.toCircle_zero, Circle.coe_one]
      simp_rw [hf0]
      rw [integral_const, MeasureTheory.probReal_univ, one_smul, mul_one,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      have hne : ((p.1 : ℤ) - (p.2 : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast heq)
      rw [Manuscript.D26.integral_fourier_eq_zero hne, mul_zero]
  have hC : (∫ t : UnitAddCircle, ((‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 : ℝ) : ℂ)) =
      ((∑' n, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hfun_eq]
    rw [← hswap]
    simp_rw [heval_each]
    have hdiag : (∑' p : ℕ × ℕ, if p.1 = p.2 then ((‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0) =
        ∑' n : ℕ, ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      have hsumm_diag : Summable (fun p : ℕ × ℕ =>
          if p.1 = p.2 then ((‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0) := by
        refine Summable.of_norm_bounded hprod_norm fun p => ?_
        split_ifs with h
        · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq, h]
        · rw [norm_zero]; positivity
      rw [hsumm_diag.tsum_prod' (fun b => summable_of_ne_finset_zero (s := {b}) fun c hc => by
        dsimp only
        exact ite_eq_right_iff.mpr fun h => absurd (Finset.mem_singleton.mpr h.symm) hc)]
      refine tsum_congr fun m => ?_
      dsimp only
      simp only [eq_comm (a := m), tsum_ite_eq]
    rw [hdiag, Complex.ofReal_tsum]
  have hR := congrArg Complex.re hC
  have hre_int : (∫ t : UnitAddCircle, ((‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ t : UnitAddCircle, ‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 := by
    rw [show (fun t : UnitAddCircle => ((‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 : ℝ) : ℂ)) =
        (fun t => (RCLike.ofReal (K := ℂ) (‖evalSeries a (AddCircle.toCircle t)‖ ^ 2))) from rfl]
    rw [integral_ofReal]
    rfl
  rw [hre_int, Complex.ofReal_re] at hR
  exact hR.symm

/-- Contraction inequality on `UnitAddCircle`: multiplying a bounded power series by any
polynomial `Q` contracts the `L²` norm of any finite subset of coefficients. -/
theorem parseval_contraction {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    {H : ℝ} (_hH : 0 ≤ H) (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries a z‖ ≤ H)
    (Q : ℂ[X]) (T : Finset ℕ) :
    ∑ n ∈ T, ‖cprod a (polySeq Q) n‖ ^ 2 ≤ H ^ 2 * ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 := by
  have hQ := summable_polySeq Q
  have haQ := summable_cprod ha hQ
  have hsq_summ : Summable (fun n => ‖cprod a (polySeq Q) n‖ ^ 2) := by
    have hp := Summable.mul_of_nonneg haQ haQ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hcomp := hp.comp_injective (i := fun n : ℕ => (n, n)) (fun _ _ h => (Prod.mk.inj h).1)
    simpa only [Function.comp_def, sq] using hcomp
  have hle_tsum : ∑ n ∈ T, ‖cprod a (polySeq Q) n‖ ^ 2 ≤ ∑' n, ‖cprod a (polySeq Q) n‖ ^ 2 :=
    hsq_summ.sum_le_tsum T (fun _ _ => sq_nonneg _)
  have hparseval_aQ := parseval_absSeries haQ
  have hparseval_Q := parseval_absSeries hQ
  have hQ_tsum : (∑' n, ‖polySeq Q n‖ ^ 2) = ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 := by
    rw [tsum_eq_sum (s := Q.support)]
    · rfl
    · intro n hn
      have hc : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp [polySeq, hc]
  have hcont_tc : Continuous (fun t : UnitAddCircle => (AddCircle.toCircle t : ℂ)) :=
    Continuous.subtypeVal (AddCircle.continuous_toCircle (T := (1 : ℝ)))
  have hint_aQ : Integrable (fun t : UnitAddCircle =>
      ‖evalSeries (cprod a (polySeq Q)) (AddCircle.toCircle t)‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hc := (continuousOn_evalSeries haQ).comp_continuous hcont_tc
      (fun t => by simp [Circle.norm_coe])
    exact (hc.norm).pow 2
  have hint_Q : Integrable (fun t : UnitAddCircle =>
      H ^ 2 * ‖evalSeries (polySeq Q) (AddCircle.toCircle t)‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hc := (continuousOn_evalSeries hQ).comp_continuous hcont_tc
      (fun t => by simp [Circle.norm_coe])
    exact continuous_const.mul ((hc.norm).pow 2)
  have hpt : ∀ t : UnitAddCircle,
      ‖evalSeries (cprod a (polySeq Q)) (AddCircle.toCircle t)‖ ^ 2 ≤
        H ^ 2 * ‖evalSeries (polySeq Q) (AddCircle.toCircle t)‖ ^ 2 := by
    intro t
    have hz : ‖(AddCircle.toCircle t : ℂ)‖ = 1 := Circle.norm_coe _
    rw [evalSeries_cprod ha hQ hz.le, norm_mul, mul_pow]
    have h1 := hbd (AddCircle.toCircle t) hz
    have h2 : ‖evalSeries a (AddCircle.toCircle t)‖ ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  calc ∑ n ∈ T, ‖cprod a (polySeq Q) n‖ ^ 2
      ≤ ∑' n, ‖cprod a (polySeq Q) n‖ ^ 2 := hle_tsum
    _ = ∫ t : UnitAddCircle,
          ‖evalSeries (cprod a (polySeq Q)) (AddCircle.toCircle t)‖ ^ 2 :=
        hparseval_aQ
    _ ≤ ∫ t : UnitAddCircle,
          H ^ 2 * ‖evalSeries (polySeq Q) (AddCircle.toCircle t)‖ ^ 2 :=
        MeasureTheory.integral_mono hint_aQ hint_Q hpt
    _ = H ^ 2 * ∫ t : UnitAddCircle,
          ‖evalSeries (polySeq Q) (AddCircle.toCircle t)‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ = H ^ 2 * ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 := by rw [← hparseval_Q, hQ_tsum]

/-- Helper: Cauchy product of `a` with `1 + C t * X ^ k` at indices `0` and `k` (`k ≥ 1`). -/
private lemma blaschke_cprod_binom (a : ℕ → ℂ) (t : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    cprod a (polySeq (1 + C t * X ^ k)) 0 = a 0 ∧
    cprod a (polySeq (1 + C t * X ^ k)) k = a k + t * a 0 := by
  constructor
  · simp [cprod, polySeq, Polynomial.coeff_X_pow, show 0 ≠ k by omega]
  · unfold cprod polySeq
    have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have h0_mem : 0 ∈ (Finset.range (k + 1)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ i ∈ ((Finset.range (k + 1)).erase k).erase 0,
        a i * (1 + C t * X ^ k).coeff (k - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      have h1 : k - i ≠ 0 := by omega
      have h2 : k - i ≠ k := by omega
      simp [Polynomial.coeff_one, h1, h2]
    rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
      show 0 ≠ k by omega, show k ≠ 0 by omega, ite_true, ite_false, add_zero, zero_add, mul_one]
    ring

/-- Helper: Cauchy product of `a` with `1 + C t₁ * X ^ j + C t₂ * X ^ (2 * j)` at `0, j, 2j`. -/
private lemma blaschke_cprod_trinom (a : ℕ → ℂ) (t₁ t₂ : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    let Q := (1 : ℂ[X]) + C t₁ * X ^ j + C t₂ * X ^ (2 * j)
    cprod a (polySeq Q) 0 = a 0 ∧
    cprod a (polySeq Q) j = a j + t₁ * a 0 ∧
    cprod a (polySeq Q) (2 * j) = a (2 * j) + t₁ * a j + t₂ * a 0 := by
  intro Q
  have hQ_coeff : ∀ m : ℕ, Q.coeff m =
      (if m = 0 then 1 else 0) + (if m = j then t₁ else 0) + (if m = 2 * j then t₂ else 0) := by
    intro m
    simp [Q, Polynomial.coeff_one]
  refine ⟨?_, ?_, ?_⟩
  · simp [cprod, polySeq, hQ_coeff, show 0 ≠ j by omega, show 0 ≠ 2 * j by omega]
  · unfold cprod polySeq
    have hj_mem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have h0_mem : 0 ∈ (Finset.range (j + 1)).erase j :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ i ∈ ((Finset.range (j + 1)).erase j).erase 0, a i * Q.coeff (j - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [hQ_coeff]
      have h1 : j - i ≠ 0 := by omega
      have h2 : j - i ≠ j := by omega
      have h3 : j - i ≠ 2 * j := by omega
      simp [h1, h2, h3]
    rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, hQ_coeff 0, hQ_coeff j]
    simp [show 0 ≠ j by omega, show 0 ≠ 2 * j by omega, show j ≠ 0 by omega, show j ≠ 2 * j by omega]
    ring
  · unfold cprod polySeq
    have h2j_mem : 2 * j ∈ Finset.range (2 * j + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h2j_mem]
    have hj_mem : j ∈ (Finset.range (2 * j + 1)).erase (2 * j) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have h0_mem : 0 ∈ ((Finset.range (2 * j + 1)).erase (2 * j)).erase j :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ i ∈ (((Finset.range (2 * j + 1)).erase (2 * j)).erase j).erase 0,
        a i * Q.coeff (2 * j - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [hQ_coeff]
      have h1 : 2 * j - i ≠ 0 := by omega
      have h2 : 2 * j - i ≠ j := by omega
      have h3 : 2 * j - i ≠ 2 * j := by omega
      simp [h1, h2, h3]
    rw [hrest, add_zero, Nat.sub_self, Nat.sub_zero, show 2 * j - j = j by omega]
    rw [hQ_coeff 0, hQ_coeff j, hQ_coeff (2 * j)]
    simp [show 0 ≠ j by omega, show 0 ≠ 2 * j by omega, show j ≠ 0 by omega,
      show j ≠ 2 * j by omega, show 2 * j ≠ 0 by omega, show 2 * j ≠ j by omega]
    ring

/-- Support L² norm of `1 + C t * X ^ k` for `k ≥ 1`. -/
private lemma blaschke_binom_norm_sq (t : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ ((1 : ℂ[X]) + C t * X ^ k).support, ‖((1 : ℂ[X]) + C t * X ^ k).coeff m‖ ^ 2 ≤
      1 + ‖t‖ ^ 2 := by
  set Q := (1 : ℂ[X]) + C t * X ^ k
  have hsub : Q.support ⊆ ({0, k} : Finset ℕ) := by
    intro m hm
    have hne := Polynomial.mem_support_iff.mp hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hne (by simp [Q, Polynomial.coeff_one, hnot.1, hnot.2])
  calc ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2
      ≤ ∑ m ∈ ({0, k} : Finset ℕ), ‖Q.coeff m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ‖Q.coeff 0‖ ^ 2 + ‖Q.coeff k‖ ^ 2 := by
        rw [Finset.sum_pair (by omega : 0 ≠ k)]
    _ = 1 + ‖t‖ ^ 2 := by
        simp [Q, Polynomial.coeff_one, show 0 ≠ k by omega, show k ≠ 0 by omega]

/-- Support L² norm of `1 + C t₁ * X ^ j + C t₂ * X ^ (2 * j)` for `j ≥ 1`. -/
private lemma blaschke_trinom_norm_sq (t₁ t₂ : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    let Q := (1 : ℂ[X]) + C t₁ * X ^ j + C t₂ * X ^ (2 * j)
    ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 ≤ 1 + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 := by
  intro Q
  have hsub : Q.support ⊆ ({0, j, 2 * j} : Finset ℕ) := by
    intro m hm
    have hne := Polynomial.mem_support_iff.mp hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hne (by simp [Q, Polynomial.coeff_one, hnot.1, hnot.2.1, hnot.2.2])
  calc ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2
      ≤ ∑ m ∈ ({0, j, 2 * j} : Finset ℕ), ‖Q.coeff m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ‖Q.coeff 0‖ ^ 2 + ‖Q.coeff j‖ ^ 2 + ‖Q.coeff (2 * j)‖ ^ 2 := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : j ≠ 2 * j), add_assoc]
    _ = 1 + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 := by
        simp [Q, Polynomial.coeff_one,
          show 0 ≠ j by omega, show 0 ≠ 2 * j by omega,
          show j ≠ 0 by omega, show j ≠ 2 * j by omega,
          show 2 * j ≠ 0 by omega, show 2 * j ≠ j by omega]

/-- Key complex norm step: if `‖a + t * b‖ ^ 2 - ‖t‖ ^ 2 ≤ 1 - ‖b‖ ^ 2` for all `t : ℂ`,
then `‖a‖ ≤ 1 - ‖b‖ ^ 2`. -/
private lemma blaschke_norm_step {a b : ℂ}
    (h : ∀ t : ℂ, ‖a + t * b‖ ^ 2 - ‖t‖ ^ 2 ≤ 1 - ‖b‖ ^ 2) :
    ‖a‖ ≤ 1 - ‖b‖ ^ 2 := by
  by_cases hb1 : 1 ≤ ‖b‖ ^ 2
  · have h0 := h 0
    simp only [zero_mul, add_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h0
    have ha0 : ‖a‖ = 0 := by nlinarith [sq_nonneg ‖a‖, norm_nonneg a]
    have hb_eq : ‖b‖ ^ 2 = 1 := by nlinarith [sq_nonneg ‖a‖]
    linarith
  · push Not at hb1
    have hd : 0 < 1 - ‖b‖ ^ 2 := by linarith
    let t : ℂ := a * starRingEnd ℂ b / ((1 - ‖b‖ ^ 2 : ℝ) : ℂ)
    have ht := h t
    have hmul : t * b = a * (((‖b‖ ^ 2 / (1 - ‖b‖ ^ 2) : ℝ) : ℂ)) := by
      dsimp only [t]
      have hcb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, mul_assoc, hcb, Complex.ofReal_div, mul_div_assoc]
    have hadd : a + t * b = a * (((1 / (1 - ‖b‖ ^ 2) : ℝ) : ℂ)) := by
      rw [hmul, ← mul_one_add]
      congr 1
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      congr 1
      field_simp [hd.ne']
      ring
    have hn1 : ‖a + t * b‖ ^ 2 = ‖a‖ ^ 2 / (1 - ‖b‖ ^ 2) ^ 2 := by
      rw [hadd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hd), mul_pow, one_div, inv_pow, div_eq_mul_inv]
    have hn2 : ‖t‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 / (1 - ‖b‖ ^ 2) ^ 2 := by
      dsimp only [t]
      rw [norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd, div_pow, mul_pow]
    rw [hn1, hn2] at ht
    have hcomb : ‖a‖ ^ 2 / (1 - ‖b‖ ^ 2) ^ 2 - ‖a‖ ^ 2 * ‖b‖ ^ 2 / (1 - ‖b‖ ^ 2) ^ 2 =
        ‖a‖ ^ 2 / (1 - ‖b‖ ^ 2) := by
      field_simp [hd.ne']
    rw [hcomb, div_le_iff₀ hd] at ht
    nlinarith [norm_nonneg a, sq_nonneg (‖a‖ - (1 - ‖b‖ ^ 2))]

/-- Wiener / Schwarz-Pick first coefficient bound (`First_Limit.tex`, eq:Wiener):
if `‖f(z)‖ ≤ H` on `‖z‖ = 1` and `k ≥ 1`, then `‖f_k‖ ≤ H - ‖f_0‖ ^ 2 / H`. -/
theorem wiener_coeff_bound {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    {H : ℝ} (hH : 0 < H) (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries a z‖ ≤ H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖a k‖ ≤ H - ‖a 0‖ ^ 2 / H := by
  have hstep : ‖a k / (H : ℂ)‖ ≤ 1 - ‖a 0 / (H : ℂ)‖ ^ 2 := by
    apply blaschke_norm_step
    intro t
    have hcon := parseval_contraction ha hH.le hbd (1 + C t * X ^ k) ({0, k} : Finset ℕ)
    rw [Finset.sum_pair (by omega : 0 ≠ k)] at hcon
    have ⟨h0, hk_eq⟩ := blaschke_cprod_binom a t hk
    rw [h0, hk_eq] at hcon
    have hQ := blaschke_binom_norm_sq t hk
    have hle : ‖a 0‖ ^ 2 + ‖a k + t * a 0‖ ^ 2 ≤ H ^ 2 * (1 + ‖t‖ ^ 2) :=
      hcon.trans (mul_le_mul_of_nonneg_left hQ (sq_nonneg H))
    have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
    have hdiv : ‖a 0‖ ^ 2 / H ^ 2 + ‖a k + t * a 0‖ ^ 2 / H ^ 2 ≤ 1 + ‖t‖ ^ 2 := by
      rw [← add_div, div_le_iff₀ hH2]
      linarith
    have h1 : ‖a 0 / (H : ℂ)‖ ^ 2 = ‖a 0‖ ^ 2 / H ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, div_pow]
    have h2 : ‖a k / (H : ℂ) + t * (a 0 / (H : ℂ))‖ ^ 2 = ‖a k + t * a 0‖ ^ 2 / H ^ 2 := by
      have : a k / (H : ℂ) + t * (a 0 / (H : ℂ)) = (a k + t * a 0) / (H : ℂ) := by ring
      rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, div_pow]
    rw [h1, h2]
    linarith
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, div_pow] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hH.le
  have hL : H * (‖a k‖ / H) = ‖a k‖ := mul_div_cancel₀ _ hH.ne'
  have hR : H * (1 - ‖a 0‖ ^ 2 / H ^ 2) = H - ‖a 0‖ ^ 2 / H := by
    field_simp [hH.ne']
  linarith

/-- Normalized second-coefficient Schwarz-Pick bound:
for `a` with `‖evalSeries a z‖ ≤ 1` on `‖z‖ = 1`, `a 0 = (r : ℂ)` (`0 < r < 1`), and `j ≥ 1`,
setting `ϕ₁ = a j / (1 - r ^ 2)` and `ϕ₂ = (a (2 * j) + r * a j ^ 2 / (1 - r ^ 2)) / (1 - r ^ 2)`,
we have `‖ϕ₁‖ ≤ 1` and `‖ϕ₂‖ ≤ 1 - ‖ϕ₁‖ ^ 2`. -/
theorem schwarz_pick_second_coeff_norm {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries a z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha0 : a 0 = (r : ℂ))
    {j : ℕ} (hj : 1 ≤ j) :
    let d : ℝ := 1 - r ^ 2
    let ϕ₁ : ℂ := a j / (d : ℂ)
    let ϕ₂ : ℂ := (a (2 * j) + (r : ℂ) * a j ^ 2 / (d : ℂ)) / (d : ℂ)
    ‖ϕ₁‖ ≤ 1 ∧ ‖ϕ₂‖ ≤ 1 - ‖ϕ₁‖ ^ 2 := by
  intro d ϕ₁ ϕ₂
  have hd : 0 < d := by dsimp only [d]; nlinarith
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hstep1 : ∀ t₁ : ℂ,
      ‖a j + t₁ * (r : ℂ)‖ ^ 2 + ‖a (2 * j) + t₁ * a j‖ ^ 2 / d ≤ d + ‖t₁‖ ^ 2 := by
    intro t₁
    let w : ℂ := a (2 * j) + t₁ * a j
    let t₂ : ℂ := (r : ℂ) * w / (d : ℂ)
    set Q := (1 : ℂ[X]) + C t₁ * X ^ j + C t₂ * X ^ (2 * j)
    have hcon := parseval_contraction ha zero_le_one hbd Q ({0, j, 2 * j} : Finset ℕ)
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : j ≠ 2 * j), one_pow, one_mul] at hcon
    have ⟨hc0, hcj, hc2j⟩ := blaschke_cprod_trinom a t₁ t₂ hj
    rw [hc0, hcj, hc2j, ha0] at hcon
    have hQ := blaschke_trinom_norm_sq t₁ t₂ hj
    have hle : ‖(r : ℂ)‖ ^ 2 + (‖a j + t₁ * (r : ℂ)‖ ^ 2 + ‖w + t₂ * (r : ℂ)‖ ^ 2) ≤
        1 + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 := by
      have : a (2 * j) + t₁ * a j + t₂ * (r : ℂ) = w + t₂ * (r : ℂ) := rfl
      rw [this] at hcon
      exact hcon.trans hQ
    have hr_norm : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hw_add : w + t₂ * (r : ℂ) = w * (((1 / d : ℝ) : ℂ)) := by
      dsimp only [t₂]
      rw [Complex.ofReal_div, Complex.ofReal_one]
      have hd_eq : (d : ℂ) = 1 - (r : ℂ) ^ 2 := by dsimp only [d]; push_cast; ring
      field_simp [hdC]
      rw [hd_eq]; ring
    have hn_add : ‖w + t₂ * (r : ℂ)‖ ^ 2 = ‖w‖ ^ 2 / d ^ 2 := by
      rw [hw_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
        mul_pow, one_div, inv_pow, div_eq_mul_inv]
    have hn_t2 : ‖t₂‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 / d ^ 2 := by
      dsimp only [t₂]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos hd, div_pow, mul_pow]
    have hdiff : ‖w‖ ^ 2 / d ^ 2 - r ^ 2 * ‖w‖ ^ 2 / d ^ 2 = ‖w‖ ^ 2 / d := by
      have hd_eq : 1 - r ^ 2 = d := rfl
      field_simp [hd.ne']
      linarith [mul_comm (‖w‖ ^ 2) d, show ‖w‖ ^ 2 * (1 - r ^ 2) = ‖w‖ ^ 2 * d by rw [hd_eq]]
    rw [hr_norm, hn_add, hn_t2] at hle
    have hsub : ‖a j + t₁ * (r : ℂ)‖ ^ 2 + (‖w‖ ^ 2 / d ^ 2 - r ^ 2 * ‖w‖ ^ 2 / d ^ 2) ≤
        (1 - r ^ 2) + ‖t₁‖ ^ 2 := by linarith
    rw [hdiff] at hsub
    exact hsub
  have hstep2 : ∀ u : ℂ, ‖ϕ₂ + u * ϕ₁‖ ^ 2 - ‖u‖ ^ 2 ≤ 1 - ‖ϕ₁‖ ^ 2 := by
    intro u
    let t₁ : ℂ := (r : ℂ) * ϕ₁ + u
    have h1 := hstep1 t₁
    have haj : a j = (d : ℂ) * ϕ₁ := by dsimp only [ϕ₁]; field_simp [hdC]
    have hterm1 : a j + t₁ * (r : ℂ) = ϕ₁ + (r : ℂ) * u := by
      dsimp only [t₁]
      rw [haj]
      have hd_eq : (d : ℂ) = 1 - (r : ℂ) ^ 2 := by dsimp only [d]; push_cast; ring
      rw [hd_eq]; ring
    have hnorm_cancel : ‖ϕ₁ + (r : ℂ) * u‖ ^ 2 - ‖(r : ℂ) * ϕ₁ + u‖ ^ 2 =
        d * (‖ϕ₁‖ ^ 2 - ‖u‖ ^ 2) := by
      have hsq : ∀ x y : ℂ, ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (x * starRingEnd ℂ y).re + ‖y‖ ^ 2 := by
        intro x y
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hsq ϕ₁ ((r : ℂ) * u), hsq ((r : ℂ) * ϕ₁) u]
      have hcross : (ϕ₁ * starRingEnd ℂ ((r : ℂ) * u)).re = ((r : ℂ) * ϕ₁ * starRingEnd ℂ u).re := by
        rw [map_mul, Complex.conj_ofReal]
        congr 1; ring
      rw [hcross, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        mul_pow, mul_pow]
      dsimp only [d]; ring
    have hterm2 : a (2 * j) + t₁ * a j = (d : ℂ) * (ϕ₂ + u * ϕ₁) := by
      dsimp only [t₁, ϕ₂, ϕ₁]
      field_simp [hdC]; ring
    have hn2 : ‖a (2 * j) + t₁ * a j‖ ^ 2 / d = d * ‖ϕ₂ + u * ϕ₁‖ ^ 2 := by
      rw [hterm2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, mul_pow]
      field_simp [hd.ne']
    rw [hterm1, hn2] at h1
    have hsub : d * (‖ϕ₁‖ ^ 2 - ‖u‖ ^ 2) + d * ‖ϕ₂ + u * ϕ₁‖ ^ 2 ≤ d := by
      dsimp only [t₁] at h1
      linarith [hnorm_cancel]
    have hdiv : (‖ϕ₁‖ ^ 2 - ‖u‖ ^ 2) + ‖ϕ₂ + u * ϕ₁‖ ^ 2 ≤ 1 := by
      nlinarith
    linarith
  have hϕ2 : ‖ϕ₂‖ ≤ 1 - ‖ϕ₁‖ ^ 2 := blaschke_norm_step hstep2
  have hϕ1 : ‖ϕ₁‖ ≤ 1 := by
    have : 0 ≤ 1 - ‖ϕ₁‖ ^ 2 := (norm_nonneg ϕ₂).trans hϕ2
    nlinarith [norm_nonneg ϕ₁]
  exact ⟨hϕ1, hϕ2⟩

/-- Helper: norm of a multiset product in `ℂ`. -/
private lemma blaschke_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Outer reflection factor of a root `α : ℂ`. -/
def reflectFactor (α : ℂ) : ℂ[X] :=
  if ‖α‖ < 1 then 1 - C (starRingEnd ℂ α) * X else X - C α

/-- Outer reflection polynomial `W` of `F : ℂ[X]`. -/
def reflectPoly (F : ℂ[X]) : ℂ[X] :=
  C F.leadingCoeff * (F.roots.map reflectFactor).prod

lemma norm_eval_reflectFactor_of_norm_eq_one (α z : ℂ) (hz : ‖z‖ = 1) :
    ‖(reflectFactor α).eval z‖ = ‖z - α‖ := by
  unfold reflectFactor
  split_ifs with h
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have hzz : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    have heq : 1 - starRingEnd ℂ α * z = z * starRingEnd ℂ (z - α) := by
      rw [map_sub, mul_sub, hzz, mul_comm]
    rw [heq, norm_mul, hz, one_mul, RCLike.norm_conj]
  · simp

lemma norm_eval_reflectPoly_of_norm_eq_one (F : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(reflectPoly F).eval z‖ = ‖F.eval z‖ := by
  unfold reflectPoly
  have hFsplit : F = C F.leadingCoeff * (F.roots.map fun α => X - C α).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits F))).symm
  conv_rhs => rw [hFsplit]
  simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
    norm_mul, blaschke_norm_multiset_prod]
  congr 1
  congr 1
  exact Multiset.map_congr rfl fun α _ => by
    simpa only [eval_sub, eval_X, eval_C] using norm_eval_reflectFactor_of_norm_eq_one α z hz

lemma norm_eval_zero_reflectPoly (F : ℂ[X]) :
    ‖(reflectPoly F).eval 0‖ = F.mahlerMeasure := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  unfold reflectPoly
  simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
    norm_mul, blaschke_norm_multiset_prod]
  congr 1
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  unfold reflectFactor
  split_ifs with h
  · simp [max_eq_left h.le]
  · push Not at h
    simp [max_eq_right h]

lemma reflectPoly_eval_zero_ne_zero {F : ℂ[X]} (hF : F ≠ 0) :
    (reflectPoly F).eval 0 ≠ 0 := by
  intro hz
  have hpos := Polynomial.mahlerMeasure_pos_of_ne_zero hF
  have h0 := norm_eval_zero_reflectPoly F
  rw [hz, norm_zero] at h0
  linarith

lemma reflectPoly_conj_eq {F : ℂ[X]} (hF : F.map (starRingEnd ℂ) = F) :
    (reflectPoly F).map (starRingEnd ℂ) = reflectPoly F := by
  unfold reflectPoly
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
  have hlc : starRingEnd ℂ F.leadingCoeff = F.leadingCoeff := by
    have hcoeff := congrArg (fun P : ℂ[X] => P.coeff F.natDegree) hF
    rw [Polynomial.coeff_map] at hcoeff
    exact hcoeff
  rw [hlc]
  congr 1
  have hroots : F.roots.map (starRingEnd ℂ) = F.roots := by
    have h1 := Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (p := F) (f := starRingEnd ℂ) (starRingEnd ℂ).injective
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits F))
    rw [hF] at h1
    exact h1
  have hmap : ∀ α : ℂ, (reflectFactor α).map (starRingEnd ℂ) = reflectFactor (starRingEnd ℂ α) := by
    intro α
    unfold reflectFactor
    rw [RCLike.norm_conj]
    split_ifs
    · simp
    · simp
  conv_rhs => rw [← hroots, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun α _ => hmap α

/-- Auxiliary: `exp(I / (n + 1))` tends to `1` and stays on the unit circle. -/
private lemma blaschke_exp_small_tendsto :
    Tendsto (fun k : ℕ => Complex.exp (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 1) := by
  have hr : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hr
    simpa only [zero_mul] using hc.mul_const Complex.I
  have he := (Complex.continuous_exp.tendsto 0).comp h0
  rw [Complex.exp_zero] at he
  exact he

/-- Auxiliary: `exp(I * x) = exp(I * y)` for `x, y ∈ (0, 1]` implies `x = y`. -/
private lemma blaschke_exp_I_inj_unit {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1)
    (h : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I)) : x = y := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_im,
    Complex.mul_re, zero_mul, sub_zero, Complex.intCast_re, Complex.re_ofNat] at him
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn0 : n = 0 := by
    by_contra hne
    have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h1 : 2 * Real.pi ≤ |(n : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    have h2 : |(n : ℝ) * (2 * Real.pi)| ≤ 1 := by
      have hd : (n : ℝ) * (2 * Real.pi) = x - y := by linarith
      rw [hd, abs_le]
      constructor <;> linarith
    linarith
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact him

/-- Auxiliary: if `‖F(z)‖ = ‖G(z)‖` for all `‖z‖ = 1`, then `F` and `G` have the same
root multiplicity at every point on the unit circle. -/
private lemma blaschke_unit_root_count_eq {F G : ℂ[X]} (hF : F ≠ 0) (hG : G ≠ 0)
    (heq : ∀ z : ℂ, ‖z‖ = 1 → ‖G.eval z‖ = ‖F.eval z‖)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    G.roots.count ζ = F.roots.count ζ := by
  have hle : ∀ P Q : ℂ[X], P ≠ 0 → Q ≠ 0 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖Q.eval z‖) →
      P.roots.count ζ ≤ Q.roots.count ζ := by
    intro P Q hP hQ hPQ
    by_contra hlt
    push Not at hlt
    set m := Q.roots.count ζ
    set n := P.roots.count ζ
    have hm : m < n := hlt
    have hQdiv : (X - C ζ) ^ m ∣ Q := by
      have hm_eq : m = Q.rootMultiplicity ζ := Polynomial.count_roots Q
      rw [hm_eq]
      exact Polynomial.pow_rootMultiplicity_dvd Q ζ
    have hPdiv : (X - C ζ) ^ n ∣ P := by
      have hn_eq : n = P.rootMultiplicity ζ := Polynomial.count_roots P
      rw [hn_eq]
      exact Polynomial.pow_rootMultiplicity_dvd P ζ
    obtain ⟨Q₁, hQ₁⟩ := hQdiv
    obtain ⟨P₁, hP₁⟩ := hPdiv
    have hQ₁_nz : Q₁.eval ζ ≠ 0 := by
      intro hz
      have hdvd : (X - C ζ) ∣ Q₁ := Polynomial.dvd_iff_isRoot.mpr hz
      obtain ⟨Q₂, hQ₂⟩ := hdvd
      have hdiv' : (X - C ζ) ^ (m + 1) ∣ Q := ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
      have hle' : m + 1 ≤ Q.rootMultiplicity ζ :=
        (Polynomial.le_rootMultiplicity_iff hQ).mpr hdiv'
      have hm_eq : m = Q.rootMultiplicity ζ := Polynomial.count_roots Q
      omega
    let seq : ℕ → ℂ := fun k => ζ * Complex.exp (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    have hseq_norm : ∀ k, ‖seq k‖ = 1 := fun k => by
      dsimp only [seq]
      rw [norm_mul, hζ, one_mul, Complex.norm_exp_ofReal_mul_I]
    have hseq_ne : ∀ k, seq k ≠ ζ := fun k heq_k => by
      dsimp only [seq] at heq_k
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
      have hexp1 : Complex.exp (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) = 1 :=
        mul_left_cancel₀ hζ0 (heq_k.trans (mul_one ζ).symm)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨r, hr⟩ := hexp1
      have him := congrArg Complex.im hr
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, Complex.intCast_im, Complex.mul_re, zero_mul,
        sub_zero, Complex.intCast_re, Complex.re_ofNat] at him
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hr0 : r = 0 := by
        by_contra hrne
        have habs : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hrne
        have h1 : 2 * Real.pi ≤ |(r : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith
        rw [← him, abs_of_pos hpos] at h1
        linarith
      subst hr0
      simp only [Int.cast_zero, zero_mul] at him
      linarith
    have hseq_lim : Tendsto seq atTop (𝓝 ζ) := by
      have h1 := blaschke_exp_small_tendsto.const_mul ζ
      rw [mul_one] at h1
      exact h1
    have hQ1_lim : Tendsto (fun k => ‖Q₁.eval (seq k)‖) atTop (𝓝 ‖Q₁.eval ζ‖) :=
      ((Q₁.continuous.tendsto ζ).comp hseq_lim).norm
    have hP1_lim : Tendsto (fun k => ‖(seq k - ζ) ^ (n - m) * P₁.eval (seq k)‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k => seq k - ζ) atTop (𝓝 0) := by
        have h := hseq_lim.sub_const ζ; rwa [sub_self] at h
      have hpow : Tendsto (fun k => (seq k - ζ) ^ (n - m)) atTop (𝓝 0) := by
        have h := hsub.pow (n - m); rwa [zero_pow (show n - m ≠ 0 by omega)] at h
      have hp1 : Tendsto (fun k => P₁.eval (seq k)) atTop (𝓝 (P₁.eval ζ)) :=
        (P₁.continuous.tendsto ζ).comp hseq_lim
      have hmul := (hpow.mul hp1).norm
      rwa [zero_mul, norm_zero] at hmul
    have heq_seq : ∀ k, ‖Q₁.eval (seq k)‖ = ‖(seq k - ζ) ^ (n - m) * P₁.eval (seq k)‖ := by
      intro k
      have h := hPQ (seq k) (hseq_norm k)
      rw [hP₁, hQ₁] at h
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow] at h ⊢
      have hnz : ‖seq k - ζ‖ ^ m ≠ 0 :=
        pow_ne_zero m (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hseq_ne k)))
      have hpow_split : ‖seq k - ζ‖ ^ n = ‖seq k - ζ‖ ^ m * ‖seq k - ζ‖ ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hm.le]
      rw [hpow_split, mul_assoc] at h
      exact mul_left_cancel₀ hnz h.symm
    have h0_eq : ‖Q₁.eval ζ‖ = 0 :=
      tendsto_nhds_unique hQ1_lim (by simpa only [heq_seq] using hP1_lim)
    exact hQ₁_nz (norm_eq_zero.mp h0_eq)
  exact le_antisymm (hle G F hG hF heq) (hle F G hF hG fun z hz => (heq z hz).symm)

/-- Invert a multiset product of linear factors `1 - C w * X` with `‖w‖ < 1` as an
absolutely summable power series. -/
private lemma blaschke_inv_prod_one_sub (S : Multiset ℂ) (hS : ∀ w ∈ S, ‖w‖ < 1) :
    ∃ invS : ℕ → ℂ, Summable (fun n => ‖invS n‖) ∧
      cprod (polySeq (S.map fun w => 1 - C w * X).prod) invS = polySeq 1 := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨polySeq 1, summable_polySeq 1, ?_⟩
    simp [cprod_polySeq_one_left]
  | cons w S ih =>
    have hw : ‖w‖ < 1 := hS w (Multiset.mem_cons_self w S)
    have hS' : ∀ u ∈ S, ‖u‖ < 1 := fun u hu => hS u (Multiset.mem_cons_of_mem hu)
    obtain ⟨invS, hsumS, hcS⟩ := ih hS'
    refine ⟨cprod (geomSeq w) invS, summable_cprod (summable_geomSeq hw) hsumS, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ← cprod_polySeq_mul]
    calc cprod (cprod (polySeq (1 - C w * X)) (polySeq (S.map fun u => 1 - C u * X).prod))
            (cprod (geomSeq w) invS)
        = cprod (cprod (polySeq (1 - C w * X)) (geomSeq w))
            (cprod (polySeq (S.map fun u => 1 - C u * X).prod) invS) := by
          rw [cprod_assoc, ← cprod_assoc (polySeq (S.map fun u => 1 - C u * X).prod),
            cprod_comm (polySeq (S.map fun u => 1 - C u * X).prod) (geomSeq w),
            cprod_assoc (geomSeq w), ← cprod_assoc]
      _ = cprod (polySeq 1) (polySeq 1) := by rw [cprod_one_sub_geomSeq, hcS]
      _ = polySeq 1 := cprod_polySeq_one_left _

/-- Auxiliary: if `W * a = W(0) * P` and `‖P‖ = ‖F‖` on `‖z‖ = 1`, then `‖evalSeries a z‖ = M(F)`
everywhere on `‖z‖ = 1`. -/
private lemma blaschke_norm_on_circle {F P : ℂ[X]} (hF : F ≠ 0) {a : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖))
    (hWa : cprod (polySeq (reflectPoly F)) a = polySeq (C ((reflectPoly F).eval 0) * P))
    (hPeq : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ = ‖F.eval z‖) :
    ∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries a z‖ = F.mahlerMeasure := by
  intro z hz
  set W := reflectPoly F
  have hW0_ne : W.eval 0 ≠ 0 := reflectPoly_eval_zero_ne_zero hF
  have hW_ne : W ≠ 0 := by intro h0; rw [h0, eval_zero] at hW0_ne; exact hW0_ne rfl
  have hcont : ContinuousOn (fun w : ℂ => ‖evalSeries a w‖) {w : ℂ | ‖w‖ ≤ 1} :=
    (continuousOn_evalSeries ha).norm
  have hpt : ∀ w : ℂ, ‖w‖ = 1 → W.eval w ≠ 0 → ‖evalSeries a w‖ = F.mahlerMeasure := by
    intro w hw hWw
    have hev := congrArg (fun s => evalSeries s w) hWa
    rw [evalSeries_cprod (summable_polySeq W) ha hw.le, evalSeries_polySeq, evalSeries_polySeq,
      eval_mul, eval_C] at hev
    have hne_norm := congrArg norm hev
    rw [norm_mul, norm_mul, norm_eval_zero_reflectPoly, hPeq w hw,
      norm_eval_reflectPoly_of_norm_eq_one F w hw] at hne_norm
    have hFnz : ‖F.eval w‖ ≠ 0 := by
      rw [← norm_eval_reflectPoly_of_norm_eq_one F w hw]
      exact norm_ne_zero_iff.mpr hWw
    exact mul_left_cancel₀ hFnz (hne_norm.trans (mul_comm _ _))
  have hexists_w : ∀ k : ℕ, ∃ w : ℂ, ‖w‖ = 1 ∧ W.eval w ≠ 0 ∧ ‖w - z‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hlim0 : Tendsto
        (fun m : ℕ => z * Complex.exp (((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) - z)
        atTop (𝓝 0) := by
      have h1 := (blaschke_exp_small_tendsto.const_mul z).sub_const z
      rwa [mul_one, sub_self] at h1
    obtain ⟨M, hM⟩ := (Metric.tendsto_nhds.mp hlim0 r hr).exists_forall_of_atTop
    let gseq : ℕ → ℂ := fun m =>
      z * Complex.exp (((1 / (((M + m + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    have hginj : Function.Injective gseq := by
      intro m₁ m₂ heqm
      dsimp only [gseq] at heqm
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
      have hexp := mul_left_cancel₀ hz0 heqm
      have hx1 : (1 : ℝ) / (((M + m₁ + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (M + m₁ + 1)]) (by positivity)
      have hx2 : (1 : ℝ) / (((M + m₂ + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (M + m₂ + 1)]) (by positivity)
      have heq_r := blaschke_exp_I_inj_unit (by positivity) hx1 (by positivity) hx2 hexp
      have hden : (((M + m₁ + 1 : ℕ) : ℝ) + 1) = (((M + m₂ + 1 : ℕ) : ℝ) + 1) := by
        have := congrArg Inv.inv heq_r
        simpa only [one_div, inv_inv] using this
      have hnat : M + m₁ + 1 = M + m₂ + 1 := by exact_mod_cast (add_right_cancel hden)
      omega
    have hnot_sub : ¬ Set.range gseq ⊆ (W.roots.toFinset : Set ℂ) := by
      intro hsub
      have hfin : (Set.range gseq).Finite := (W.roots.toFinset.finite_toSet).subset hsub
      exact (Set.infinite_range_of_injective hginj) hfin
    rw [Set.not_subset] at hnot_sub
    obtain ⟨w, ⟨m, rfl⟩, hw_not⟩ := hnot_sub
    refine ⟨gseq m, ?_, ?_, ?_⟩
    · dsimp only [gseq]; rw [norm_mul, hz, one_mul, Complex.norm_exp_ofReal_mul_I]
    · intro hroot
      exact hw_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hW_ne).mpr hroot)))
    · have hdist := hM (M + m + 1) (by omega)
      rw [dist_zero_right] at hdist
      exact hdist
  choose w hw_norm hw_nz hw_close using hexists_w
  have hw_lim : Tendsto w atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [dist_eq_norm]
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (hw_close k).trans (hle.trans_lt hK)
  have hcont_at : ContinuousWithinAt (fun u : ℂ => ‖evalSeries a u‖) {u : ℂ | ‖u‖ ≤ 1} z :=
    hcont z (by simp [hz])
  have hw_in : ∀ k, w k ∈ {u : ℂ | ‖u‖ ≤ 1} := fun k => by simp [hw_norm k]
  have hlim_val : Tendsto (fun k => ‖evalSeries a (w k)‖) atTop (𝓝 ‖evalSeries a z‖) :=
    hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim
      (Eventually.of_forall hw_in))
  have hconst_val : ∀ k, ‖evalSeries a (w k)‖ = F.mahlerMeasure := fun k =>
    hpt (w k) (hw_norm k) (hw_nz k)
  exact tendsto_nhds_unique hlim_val (by simp_rw [hconst_val]; exact tendsto_const_nhds)

/-- Auxiliary cancellation in Cauchy product: `(A * D) * (B * invD) = A * B` when `D * invD = 1`. -/
private lemma blaschke_cprod_cancel (A D B : ℂ[X]) (invD : ℕ → ℂ)
    (hinv : cprod (polySeq D) invD = polySeq 1) :
    cprod (polySeq (A * D)) (cprod (polySeq B) invD) = polySeq (A * B) := by
  rw [← cprod_polySeq_mul A D, cprod_assoc, ← cprod_assoc (polySeq D),
    cprod_comm (polySeq D) (polySeq B), cprod_assoc (polySeq B), hinv,
    cprod_polySeq_one_right, cprod_polySeq_mul]

/-- Blaschke outer reflection pair (`First_Limit.tex`, Section 2.1):
for `F, G : ℂ[X]` with `F ≠ 0` and `‖G(z)‖ = ‖F(z)‖` on `‖z‖ = 1`, setting `W = reflectPoly F`,
there exist absolutely summable power series `f, g : ℕ → ℂ` such that:
1. `W * f = W(0) * F` and `W * g = W(0) * G` as formal power series,
2. `f 0 = F.eval 0` and `g 0 = G.eval 0`,
3. `‖evalSeries f z‖ = F.mahlerMeasure` and `‖evalSeries g z‖ = F.mahlerMeasure` for all `‖z‖ = 1`,
4. `cprod f (polySeq G) = cprod g (polySeq F)`,
5. if `F` and `G` have real coefficients, so do `f` and `g`. -/
theorem blaschke_pair {F G : ℂ[X]} (hF : F ≠ 0)
    (heq : ∀ z : ℂ, ‖z‖ = 1 → ‖G.eval z‖ = ‖F.eval z‖) :
    let W := reflectPoly F
    ∃ f g : ℕ → ℂ,
      Summable (fun n => ‖f n‖) ∧
      Summable (fun n => ‖g n‖) ∧
      cprod (polySeq W) f = polySeq (C (W.eval 0) * F) ∧
      cprod (polySeq W) g = polySeq (C (W.eval 0) * G) ∧
      f 0 = F.eval 0 ∧
      g 0 = G.eval 0 ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries f z‖ = F.mahlerMeasure) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalSeries g z‖ = F.mahlerMeasure) ∧
      cprod f (polySeq G) = cprod g (polySeq F) ∧
      (F.map (starRingEnd ℂ) = F → G.map (starRingEnd ℂ) = G →
        (∀ n, starRingEnd ℂ (f n) = f n) ∧ (∀ n, starRingEnd ℂ (g n) = g n)) := by
  intro W
  have hG : G ≠ 0 := by
    intro hG0
    have hparseval := parseval_absSeries (summable_polySeq F)
    have hint0 : (∫ t : UnitAddCircle,
        ‖evalSeries (polySeq F) (AddCircle.toCircle t)‖ ^ 2) = 0 := by
      have hzero : ∀ t : UnitAddCircle,
          ‖evalSeries (polySeq F) (AddCircle.toCircle t)‖ ^ 2 = 0 := fun t => by
        rw [evalSeries_polySeq]
        have h := heq (AddCircle.toCircle t) (Circle.norm_coe _)
        rw [hG0, eval_zero, norm_zero] at h
        rw [← h, zero_pow (by norm_num : 2 ≠ 0)]
      simp_rw [hzero]
      exact integral_zero _ _
    rw [hint0] at hparseval
    have hF_sq_summ : Summable (fun n => ‖polySeq F n‖ ^ 2) := by
      refine summable_of_ne_finset_zero (s := F.support) fun n hn => ?_
      simp [polySeq, Polynomial.notMem_support_iff.mp hn]
    have hlc_le : ‖polySeq F F.natDegree‖ ^ 2 ≤ ∑' n, ‖polySeq F n‖ ^ 2 :=
      hF_sq_summ.le_tsum F.natDegree (fun _ _ => sq_nonneg _)
    rw [hparseval] at hlc_le
    have hlc_nz : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
    have hpos : 0 < ‖polySeq F F.natDegree‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlc_nz)
    linarith
  set U_F := F.roots.filter (fun α => ‖α‖ = 1)
  set U_G := G.roots.filter (fun α => ‖α‖ = 1)
  have hU_eq : U_G = U_F := by
    ext ζ
    simp only [U_G, U_F, Multiset.count_filter]
    split_ifs with hζ
    · exact blaschke_unit_root_count_eq hF hG heq hζ
    · rfl
  set I_F := F.roots.filter (fun α => ‖α‖ < 1)
  set O_F := F.roots.filter (fun α => 1 < ‖α‖)
  set N_F := F.roots.filter (fun α => ‖α‖ ≠ 1)
  set N_G := G.roots.filter (fun α => ‖α‖ ≠ 1)
  have hNF_split : N_F = I_F + O_F := by
    ext α
    simp only [N_F, I_F, O_F, Multiset.count_add, Multiset.count_filter]
    rcases lt_trichotomy ‖α‖ 1 with hlt | heq1 | hgt
    · have hne : ‖α‖ ≠ 1 := ne_of_lt hlt
      have hngt : ¬ (1 < ‖α‖) := not_lt.mpr hlt.le
      simp [hne, hlt, hngt]
    · simp [heq1]
    · have hne : ‖α‖ ≠ 1 := ne_of_gt hgt
      have hnlt : ¬ (‖α‖ < 1) := not_lt.mpr hgt.le
      simp [hne, hnlt, hgt]
  have hF_roots_split : F.roots = U_F + N_F := by
    simpa [U_F, N_F] using (Multiset.filter_add_not (fun α : ℂ => ‖α‖ = 1) F.roots).symm
  have hG_roots_split : G.roots = U_G + N_G := by
    simpa [U_G, N_G] using (Multiset.filter_add_not (fun α : ℂ => ‖α‖ = 1) G.roots).symm
  set P_unit : ℂ[X] := (U_F.map fun α => X - C α).prod
  set P_NF : ℂ[X] := (N_F.map fun α => X - C α).prod
  set P_NG : ℂ[X] := (N_G.map fun α => X - C α).prod
  set Q_IF : ℂ[X] := (I_F.map fun α => 1 - C (starRingEnd ℂ α) * X).prod
  set P_OF : ℂ[X] := (O_F.map fun α => X - C α).prod
  have hF_fac : F = C F.leadingCoeff * P_unit * P_NF := by
    have hsplit := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits F))).symm
    conv_lhs => rw [hsplit]
    rw [hF_roots_split, Multiset.map_add, Multiset.prod_add, mul_assoc]
  have hG_fac : G = C G.leadingCoeff * P_unit * P_NG := by
    have hsplit := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits G))).symm
    conv_lhs => rw [hsplit]
    rw [hG_roots_split, hU_eq, Multiset.map_add, Multiset.prod_add, mul_assoc]
  have hW_fac : W = C F.leadingCoeff * P_unit * (Q_IF * P_OF) := by
    dsimp only [W]
    unfold reflectPoly
    rw [hF_roots_split, hNF_split, Multiset.map_add, Multiset.prod_add,
      Multiset.map_add, Multiset.prod_add]
    have hU_ref : U_F.map reflectFactor = U_F.map fun α => X - C α := by
      refine Multiset.map_congr rfl fun α hα => ?_
      have h1 : ‖α‖ = 1 := (Multiset.mem_filter.mp hα).2
      simp [reflectFactor, h1]
    have hI_ref : I_F.map reflectFactor = I_F.map fun α => 1 - C (starRingEnd ℂ α) * X := by
      refine Multiset.map_congr rfl fun α hα => ?_
      have h1 : ‖α‖ < 1 := (Multiset.mem_filter.mp hα).2
      simp [reflectFactor, h1]
    have hO_ref : O_F.map reflectFactor = O_F.map fun α => X - C α := by
      refine Multiset.map_congr rfl fun α hα => ?_
      have h1 : 1 < ‖α‖ := (Multiset.mem_filter.mp hα).2
      simp [reflectFactor, not_lt.mpr h1.le]
    rw [hU_ref, hI_ref, hO_ref, mul_assoc]
  set d₀ : ℂ := (O_F.map fun α => -α).prod
  have hd₀_ne : d₀ ≠ 0 := by
    intro hz
    rw [Multiset.prod_eq_zero_iff] at hz
    obtain ⟨α, hα, h0⟩ := Multiset.mem_map.mp hz
    have hgt : 1 < ‖α‖ := (Multiset.mem_filter.mp hα).2
    have hα0 : α = 0 := neg_eq_zero.mp h0
    rw [hα0, norm_zero] at hgt
    linarith
  have hPOF_eq : P_OF = C d₀ * ((O_F.map fun α => α⁻¹).map fun w => 1 - C w * X).prod := by
    dsimp only [P_OF, d₀]
    have hfac : ∀ α ∈ O_F, X - C α = C (-α) * (1 - C α⁻¹ * X) := fun α hα => by
      have hgt : 1 < ‖α‖ := (Multiset.mem_filter.mp hα).2
      have hα_ne : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hα_ne]
      simp only [map_neg, map_one]
      ring
    have hmap1 : O_F.map (fun α => X - C α) =
        O_F.map (fun α => C (-α) * (1 - C α⁻¹ * X)) := Multiset.map_congr rfl hfac
    rw [hmap1, Multiset.prod_map_mul, Multiset.map_map]
    congr 1
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  let S_inv : Multiset ℂ := I_F.map (starRingEnd ℂ) + O_F.map Inv.inv
  have hS_inv_lt : ∀ w ∈ S_inv, ‖w‖ < 1 := by
    intro w hw
    rcases Multiset.mem_add.mp hw with h1 | h2
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp h1
      rw [RCLike.norm_conj]
      exact (Multiset.mem_filter.mp hα).2
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp h2
      have hgt : 1 < ‖α‖ := (Multiset.mem_filter.mp hα).2
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨invS, hinvS_sum, hinvS_eq⟩ := blaschke_inv_prod_one_sub S_inv hS_inv_lt
  have hD_eq : Q_IF * P_OF = C d₀ * (S_inv.map fun w => 1 - C w * X).prod := by
    dsimp only [S_inv]
    rw [hPOF_eq, Multiset.map_add, Multiset.prod_add]
    have hQ : Q_IF = ((I_F.map (starRingEnd ℂ)).map fun w => 1 - C w * X).prod := by
      rw [Multiset.map_map]; rfl
    rw [← hQ]
    ring
  let invD : ℕ → ℂ := fun n => d₀⁻¹ * invS n
  have hinvD_sum : Summable (fun n => ‖invD n‖) := by
    have := hinvS_sum.mul_left ‖d₀⁻¹‖
    refine Summable.congr this fun n => ?_
    dsimp only [invD]; rw [norm_mul]
  have hinvD_eq : cprod (polySeq (Q_IF * P_OF)) invD = polySeq 1 := by
    rw [hD_eq, ← cprod_polySeq_mul]
    have hCd0 : cprod (polySeq (C d₀)) invD = invS := by
      ext n
      unfold cprod polySeq
      rw [Finset.sum_eq_single 0]
      · simp [invD, mul_inv_cancel_left₀ hd₀_ne]
      · intro k _ hk; simp [Polynomial.coeff_C, hk]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    rw [cprod_comm (polySeq (C d₀)), cprod_assoc, hCd0, hinvS_eq]
  have hFlc_ne : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  let coeffG : ℂ := W.eval 0 * G.leadingCoeff / F.leadingCoeff
  let f : ℕ → ℂ := cprod (polySeq (C (W.eval 0) * P_NF)) invD
  let g : ℕ → ℂ := cprod (polySeq (C coeffG * P_NG)) invD
  have hf_sum : Summable (fun n => ‖f n‖) := summable_cprod (summable_polySeq _) hinvD_sum
  have hg_sum : Summable (fun n => ‖g n‖) := summable_cprod (summable_polySeq _) hinvD_sum
  have hWf : cprod (polySeq W) f = polySeq (C (W.eval 0) * F) := by
    have h1 : cprod (polySeq W) f =
        polySeq (C F.leadingCoeff * P_unit * (C (W.eval 0) * P_NF)) := by
      have h0 := blaschke_cprod_cancel (C F.leadingCoeff * P_unit) (Q_IF * P_OF)
        (C (W.eval 0) * P_NF) invD hinvD_eq
      rwa [← hW_fac] at h0
    rw [h1]
    apply congrArg polySeq
    have h2 : C (W.eval 0) * F = C (W.eval 0) * (C F.leadingCoeff * P_unit * P_NF) :=
      congrArg (fun P => C (W.eval 0) * P) hF_fac
    rw [h2]; ring
  have hWg : cprod (polySeq W) g = polySeq (C (W.eval 0) * G) := by
    have h1 : cprod (polySeq W) g =
        polySeq (C F.leadingCoeff * P_unit * (C coeffG * P_NG)) := by
      have h0 := blaschke_cprod_cancel (C F.leadingCoeff * P_unit) (Q_IF * P_OF)
        (C coeffG * P_NG) invD hinvD_eq
      rwa [← hW_fac] at h0
    rw [h1]
    apply congrArg polySeq
    have h2 : C (W.eval 0) * G = C (W.eval 0) * (C G.leadingCoeff * P_unit * P_NG) :=
      congrArg (fun P => C (W.eval 0) * P) hG_fac
    rw [h2]
    have hC : C F.leadingCoeff * C coeffG = C (W.eval 0) * C G.leadingCoeff := by
      dsimp only [coeffG]
      rw [← C_mul, ← C_mul]
      congr 1
      field_simp [hFlc_ne]
    calc C F.leadingCoeff * P_unit * (C coeffG * P_NG)
        = (C F.leadingCoeff * C coeffG) * P_unit * P_NG := by ring
      _ = C (W.eval 0) * C G.leadingCoeff * P_unit * P_NG := by rw [hC]
      _ = C (W.eval 0) * (C G.leadingCoeff * P_unit * P_NG) := by ring
  have hW0_ne : W.eval 0 ≠ 0 := reflectPoly_eval_zero_ne_zero hF
  have hW0_coeff : polySeq W 0 ≠ 0 := by simpa [polySeq, coeff_zero_eq_eval_zero] using hW0_ne
  have hf0 : f 0 = F.eval 0 := by
    have h0 := congrFun hWf 0
    rw [cprod_zero_at_zero] at h0
    simp only [polySeq, coeff_zero_eq_eval_zero, eval_mul, eval_C] at h0
    exact mul_left_cancel₀ hW0_ne h0
  have hg0 : g 0 = G.eval 0 := by
    have h0 := congrFun hWg 0
    rw [cprod_zero_at_zero] at h0
    simp only [polySeq, coeff_zero_eq_eval_zero, eval_mul, eval_C] at h0
    exact mul_left_cancel₀ hW0_ne h0
  have hcross : cprod f (polySeq G) = cprod g (polySeq F) := by
    apply cprod_left_injective hW0_coeff
    rw [← cprod_assoc, hWf, ← cprod_assoc, hWg, cprod_polySeq_mul, cprod_polySeq_mul]
    congr 1; ring
  refine ⟨f, g, hf_sum, hg_sum, hWf, hWg, hf0, hg0,
    blaschke_norm_on_circle hF hf_sum hWf (fun _ _ => rfl),
    blaschke_norm_on_circle hF hg_sum hWg heq,
    hcross, ?_⟩
  intro hFconj hGconj
  have hWconj : W.map (starRingEnd ℂ) = W := reflectPoly_conj_eq hFconj
  have hpoly_conj : ∀ P : ℂ[X], P.map (starRingEnd ℂ) = P →
      (fun n => starRingEnd ℂ (polySeq P n)) = polySeq P := fun P hP => by
    ext n
    have h := congrArg (fun Q : ℂ[X] => Q.coeff n) hP
    simpa [polySeq, Polynomial.coeff_map] using h
  have hW0_conj : starRingEnd ℂ (W.eval 0) = W.eval 0 := by
    have := congrFun (hpoly_conj W hWconj) 0
    simpa [polySeq, coeff_zero_eq_eval_zero] using this
  have hCF_conj : (C (W.eval 0) * F).map (starRingEnd ℂ) = C (W.eval 0) * F := by
    rw [Polynomial.map_mul, Polynomial.map_C, hW0_conj, hFconj]
  have hCG_conj : (C (W.eval 0) * G).map (starRingEnd ℂ) = C (W.eval 0) * G := by
    rw [Polynomial.map_mul, Polynomial.map_C, hW0_conj, hGconj]
  have hf_conj : (fun n => starRingEnd ℂ (f n)) = f := by
    apply cprod_left_injective hW0_coeff
    calc cprod (polySeq W) (fun n => starRingEnd ℂ (f n))
        = cprod (fun n => starRingEnd ℂ (polySeq W n)) (fun n => starRingEnd ℂ (f n)) := by
          rw [hpoly_conj W hWconj]
      _ = fun n => starRingEnd ℂ (cprod (polySeq W) f n) := cprod_conj _ _
      _ = fun n => starRingEnd ℂ (polySeq (C (W.eval 0) * F) n) := by rw [hWf]
      _ = polySeq (C (W.eval 0) * F) := hpoly_conj _ hCF_conj
      _ = cprod (polySeq W) f := hWf.symm
  have hg_conj : (fun n => starRingEnd ℂ (g n)) = g := by
    apply cprod_left_injective hW0_coeff
    calc cprod (polySeq W) (fun n => starRingEnd ℂ (g n))
        = cprod (fun n => starRingEnd ℂ (polySeq W n)) (fun n => starRingEnd ℂ (g n)) := by
          rw [hpoly_conj W hWconj]
      _ = fun n => starRingEnd ℂ (cprod (polySeq W) g n) := cprod_conj _ _
      _ = fun n => starRingEnd ℂ (polySeq (C (W.eval 0) * G) n) := by rw [hWg]
      _ = polySeq (C (W.eval 0) * G) := hpoly_conj _ hCG_conj
      _ = cprod (polySeq W) g := hWg.symm
  exact ⟨fun n => congrFun hf_conj n, fun n => congrFun hg_conj n⟩

end FirstLimit
