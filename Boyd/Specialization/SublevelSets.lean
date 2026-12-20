module

public import Boyd.Specialization.NewtonDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- Evaluate a 1D complex Laurent polynomial `P : ℤ →₀ ℂ` on `UnitAddCircle`. -/
def eval1 (P : ℤ →₀ ℂ) (t : UnitAddCircle) : ℂ :=
  P.sum fun m c => c * (AddCircle.fourier m t : ℂ)

theorem eval1_cont (P : ℤ →₀ ℂ) : Continuous (eval1 P) := by
  change Continuous (fun t : UnitAddCircle => ∑ m ∈ P.support, P m * (AddCircle.fourier m t : ℂ))
  have hcont : ∀ s : Finset ℤ,
      Continuous (fun t : UnitAddCircle => ∑ m ∈ s, P m * (AddCircle.fourier m t : ℂ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (AddCircle.fourier a).continuous).add ih
  exact hcont P.support

theorem eval1_smul (a : ℂ) (P : ℤ →₀ ℂ) (t : UnitAddCircle) :
    eval1 (a • P) t = a * eval1 P t := by
  unfold eval1
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
  apply Finset.sum_congr rfl
  intro m _; ring

theorem eval1_shift (n : ℤ) (P : ℤ →₀ ℂ) (t : UnitAddCircle) :
    ‖eval1 (P.mapDomain (fun m => m - n)) t‖ = ‖eval1 P t‖ := by
  have heq : eval1 (P.mapDomain (fun m => m - n)) t =
      (AddCircle.fourier (-n) t : ℂ) * eval1 P t := by
    unfold eval1
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hadd : (AddCircle.fourier (m - n) t : ℂ) =
        (AddCircle.fourier (-n) t : ℂ) * (AddCircle.fourier m t : ℂ) := by
      simp only [AddCircle.fourier_apply, sub_eq_neg_add, add_smul, AddCircle.toCircle_add,
        Circle.coe_mul]
    dsimp only
    rw [hadd]; ring
  rw [heq, norm_mul]
  have hn1 : ‖(AddCircle.fourier (-n) t : ℂ)‖ = 1 := by
    simp [AddCircle.fourier_apply]
  rw [hn1, one_mul]

/-- Multiplication by a nonzero integer `m` on `UnitAddCircle` preserves normalized Haar measure. -/
theorem zsmul_measurePreserving {m : ℤ} (hm : m ≠ 0) :
    MeasurePreserving (fun t : UnitAddCircle => m • t)
      (volume : Measure UnitAddCircle) volume := by
  have hcont : Continuous (fun t : UnitAddCircle => m • t) := continuous_zsmul m
  have hmeas : Measurable (fun t : UnitAddCircle => m • t) := hcont.measurable
  refine ⟨hmeas, ?_⟩
  let μ' : Measure UnitAddCircle := Measure.map (fun t : UnitAddCircle => m • t) volume
  have hprob : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hsurj : Function.Surjective (fun t : UnitAddCircle => m • t) := by
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H r =>
      refine ⟨(r / (m : ℝ) : UnitAddCircle), ?_⟩
      change m • ((r / (m : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [mul_div_cancel₀ r hmR]
  have hinv : Measure.IsAddLeftInvariant μ' := by
    constructor
    intro a
    obtain ⟨b, rfl⟩ := hsurj a
    change Measure.map (m • b + ·) (Measure.map (fun t : UnitAddCircle => m • t) volume) =
      Measure.map (fun t : UnitAddCircle => m • t) volume
    rw [Measure.map_map (continuous_const_add (m • b)).measurable hmeas]
    have hcomp : ((m • b + ·) ∘ fun t : UnitAddCircle => m • t) =
        ((fun t : UnitAddCircle => m • t) ∘ (b + ·)) := by
      funext t; simp [Function.comp_apply, smul_add]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_add b).measurable,
      (measurePreserving_add_left volume b).map_eq]
  have heq : μ' = Measure.addHaarScalarFactor μ' volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  have hc1 : Measure.addHaarScalarFactor μ' volume = 1 := by
    have h1 : μ' Set.univ = 1 := measure_univ
    rw [heq, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_eq_one.mp h1
  change μ' = volume
  rw [heq, hc1, one_smul]

/-- For `m ≠ 0` and `η ≥ 0`, `μ({h | ‖e^{2πi m h} - 1‖ < η}) ≤ η`. -/
theorem char_sub_one_small {m : ℤ} (hm : m ≠ 0) {η : ℝ} (hη : 0 ≤ η) :
    (volume {h : UnitAddCircle | ‖(AddCircle.fourier m h : ℂ) - 1‖ < η}).toReal ≤ η := by
  have hpre : {h : UnitAddCircle | ‖(AddCircle.fourier m h : ℂ) - 1‖ < η} =
      (fun h : UnitAddCircle => m • h) ⁻¹' {u : UnitAddCircle | ‖(AddCircle.toCircle u : ℂ) - 1‖ < η} := by
    ext h; simp [AddCircle.fourier_apply]
  rw [hpre]
  have hmeas_set : MeasurableSet {u : UnitAddCircle | ‖(AddCircle.toCircle u : ℂ) - 1‖ < η} :=
    measurableSet_lt ((AddCircle.continuous_toCircle.subtypeVal.sub continuous_const).norm.measurable)
      measurable_const
  rw [(zsmul_measurePreserving hm).measure_preimage hmeas_set.nullMeasurableSet]
  by_cases hη1 : 1 ≤ η
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)).trans (by simpa using hη1)
  push Not at hη1
  let S : Set UnitAddCircle := {u | ‖(AddCircle.toCircle u : ℂ) - 1‖ < η}
  have hvol : (volume S).toReal = ∫ u : UnitAddCircle, S.indicator (fun _ => (1 : ℝ)) u := by
    rw [integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [hvol]
  have hint_eq : (∫ u : UnitAddCircle, S.indicator (fun _ => (1 : ℝ)) u) =
      ∫ x in Set.Ioc (0 : ℝ) 1, S.indicator (fun _ => (1 : ℝ)) (x : UnitAddCircle) := by
    change ∫ u : AddCircle (1 : ℝ), S.indicator (fun _ => (1 : ℝ)) u ∂AddCircle.haarAddCircle = _
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    have h := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ) (S.indicator (fun _ => (1 : ℝ)))
    rw [zero_add] at h
    exact h.symm
  rw [hint_eq]
  let Tset : Set ℝ := Set.Ioc 0 (η / 4) ∪ Set.Ioc (1 - η / 4) 1
  have hsub : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      S.indicator (fun _ => (1 : ℝ)) (x : UnitAddCircle) ≤ Tset.indicator (fun _ => (1 : ℝ)) x := by
    intro x hx
    by_cases hmem : (x : UnitAddCircle) ∈ S
    · have hxT : x ∈ Tset := by
        have hnorm : ‖(AddCircle.toCircle (x : UnitAddCircle) : ℂ) - 1‖ = 2 * Real.sin (π * x) := by
          have hexp : (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
              Complex.exp (2 * π * Complex.I * x) := by
            rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
            congr 1; push_cast; ring
          rw [hexp]
          have hfac : Complex.exp (2 * π * Complex.I * x) - 1 =
              Complex.exp (π * Complex.I * x) *
                (Complex.exp (π * Complex.I * x) - Complex.exp (-(π * Complex.I * x))) := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            · congr 1; ring
            · have : (π : ℂ) * Complex.I * x + -((π : ℂ) * Complex.I * x) = 0 := by ring
              rw [this, Complex.exp_zero]
          rw [hfac, norm_mul]
          have h1 : ‖Complex.exp ((π : ℂ) * Complex.I * x)‖ = 1 := by
            rw [show (π : ℂ) * Complex.I * x = ((π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I (π * x)
          have h2 : Complex.exp ((π : ℂ) * Complex.I * x) - Complex.exp (-((π : ℂ) * Complex.I * x)) =
              2 * Complex.I * Complex.sin ((π * x : ℝ) : ℂ) := by
            rw [Complex.sin]
            have h1' : ((π * x : ℝ) : ℂ) * Complex.I = (π : ℂ) * Complex.I * x := by push_cast; ring
            have h2' : -((π * x : ℝ) : ℂ) * Complex.I = -((π : ℂ) * Complex.I * x) := by push_cast; ring
            rw [h1', h2']
            have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
            field_simp [hI]
            rw [Complex.I_sq]; ring
          rw [h1, one_mul, h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
          have hsin_nn : 0 ≤ Real.sin (π * x) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])
          rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsin_nn]
        have hlt : 2 * Real.sin (π * x) < η := by
          rw [← hnorm]
          exact hmem
        by_cases hx2 : x ≤ 1 / 2
        · left
          have hsin : 2 / π * (π * x) ≤ Real.sin (π * x) :=
            Real.mul_le_sin (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx2])
          have h4x : 4 * x ≤ 2 * Real.sin (π * x) := by
            have : 2 / π * (π * x) = 2 * x := by field_simp [pi_ne_zero]
            linarith
          exact ⟨hx.1, by linarith⟩
        · right
          push Not at hx2
          have hsin : 2 / π * (π * (1 - x)) ≤ Real.sin (π * (1 - x)) :=
            Real.mul_le_sin (by nlinarith [pi_pos, hx.2]) (by nlinarith [pi_pos, hx2])
          have hsym : Real.sin (π * (1 - x)) = Real.sin (π * x) := by
            rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
          have h4x : 4 * (1 - x) ≤ 2 * Real.sin (π * x) := by
            have : 2 / π * (π * (1 - x)) = 2 * (1 - x) := by field_simp [pi_ne_zero]
            linarith
          exact ⟨by linarith, hx.2⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hxT]
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_apply_nonneg (fun _ => zero_le_one)
  have hTmeas : MeasurableSet Tset := measurableSet_Ioc.union measurableSet_Ioc
  have hTfin : volume Tset < ⊤ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_Ioc_lt_top, measure_Ioc_lt_top⟩)
  have hTint : Integrable (Tset.indicator (fun _ => (1 : ℝ))) (volume.restrict (Set.Ioc 0 1)) :=
    (integrable_const (1 : ℝ)).indicator hTmeas
  have hSint : Integrable (fun x : ℝ => S.indicator (fun _ => (1 : ℝ)) (x : UnitAddCircle))
      (volume.restrict (Set.Ioc 0 1)) := by
    have hcomp : (fun x : ℝ => S.indicator (fun _ => (1 : ℝ)) (x : UnitAddCircle)) =
        (((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' S).indicator (fun _ => (1 : ℝ))) := by
      funext x; by_cases h : (x : UnitAddCircle) ∈ S <;> simp [h]
    rw [hcomp]
    exact (integrable_const (1 : ℝ)).indicator
      (hmeas_set.preimage (QuotientAddGroup.continuous_mk.measurable))
  calc
    ∫ x in Set.Ioc (0 : ℝ) 1, S.indicator (fun _ => (1 : ℝ)) (x : UnitAddCircle)
      ≤ ∫ x in Set.Ioc (0 : ℝ) 1, Tset.indicator (fun _ => (1 : ℝ)) x := by
        apply setIntegral_mono_on hSint hTint measurableSet_Ioc hsub
    _ ≤ ∫ x, Tset.indicator (fun _ => (1 : ℝ)) x := by
        apply setIntegral_le_integral
        · exact (integrable_indicator_iff hTmeas).mpr (integrableOn_const (hs := hTfin.ne))
        · exact Eventually.of_forall (fun _ => Set.indicator_apply_nonneg (fun _ => zero_le_one))
    _ = (volume Tset).toReal := by
        rw [integral_indicator hTmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    _ ≤ (volume (Set.Ioc (0 : ℝ) (η / 4))).toReal + (volume (Set.Ioc (1 - η / 4) 1)).toReal := by
        have hfin : volume (Set.Ioc (0 : ℝ) (η / 4)) + volume (Set.Ioc (1 - η / 4) 1) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨measure_Ioc_lt_top.ne, measure_Ioc_lt_top.ne⟩
        have hle : volume Tset ≤ volume (Set.Ioc (0 : ℝ) (η / 4)) + volume (Set.Ioc (1 - η / 4) 1) :=
          measure_union_le _ _
        exact (ENNReal.toReal_mono hfin hle).trans_eq
          (ENNReal.toReal_add measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)
    _ ≤ η := by
        rw [Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith)]
        linarith

/-- Fubini identity: `∫ h, μ(E ∩ (E - h)) = μ(E)^2` on `UnitAddCircle`. -/
theorem fubini_inter_sq {E : Set UnitAddCircle} (hE : MeasurableSet E) :
    ∫ h : UnitAddCircle, (volume {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E}).toReal =
      ((volume E).toReal) ^ 2 := by
  let f (h t : UnitAddCircle) : ℝ := E.indicator (fun _ => (1 : ℝ)) t * E.indicator (fun _ => (1 : ℝ)) (t + h)
  have hf_meas : Measurable (Function.uncurry f) := by
    have h1 : Measurable (fun p : UnitAddCircle × UnitAddCircle => E.indicator (fun _ => (1 : ℝ)) p.2) :=
      (measurable_const.indicator hE).comp measurable_snd
    have h2 : Measurable (fun p : UnitAddCircle × UnitAddCircle => E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1)) :=
      (measurable_const.indicator hE).comp (measurable_snd.add measurable_fst)
    exact h1.mul h2
  have hf_int : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    filter_upwards with p
    dsimp only [Function.uncurry, f]
    have hnn : 0 ≤ E.indicator (fun _ => (1 : ℝ)) p.2 * E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1) :=
      mul_nonneg (Set.indicator_apply_nonneg (fun _ => zero_le_one))
        (Set.indicator_apply_nonneg (fun _ => zero_le_one))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 : E.indicator (fun _ => (1 : ℝ)) p.2 ≤ 1 := by
      by_cases hp : p.2 ∈ E <;> simp [hp]
    have h2 : E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1) ≤ 1 := by
      by_cases hp : p.2 + p.1 ∈ E <;> simp [hp]
    nlinarith [Set.indicator_apply_nonneg (s := E) (f := fun _ => (1 : ℝ)) (a := p.2) (fun _ => zero_le_one)]
  have hlhs : ∀ h : UnitAddCircle,
      (volume {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E}).toReal = ∫ t, f h t := by
    intro h
    have hset : {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E} = E ∩ ((· + h) ⁻¹' E) := rfl
    have hms : MeasurableSet (E ∩ ((· + h) ⁻¹' E)) :=
      hE.inter (hE.preimage (continuous_add_const h).measurable)
    have hfun : f h = (E ∩ ((· + h) ⁻¹' E)).indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht1 : t ∈ E <;> by_cases ht2 : t + h ∈ E <;> simp [f, ht1, ht2]
    rw [hset, hfun, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  simp_rw [hlhs]
  rw [integral_integral_swap hf_int]
  have hinner : ∀ t : UnitAddCircle, (∫ h, f h t) = E.indicator (fun _ => (1 : ℝ)) t * (volume E).toReal := by
    intro t
    change (∫ h, E.indicator (fun _ => (1 : ℝ)) t * E.indicator (fun _ => (1 : ℝ)) (t + h)) = _
    rw [integral_const_mul, integral_add_left_eq_self (E.indicator (fun _ => (1 : ℝ))) t,
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  simp_rw [hinner]
  rw [integral_mul_const, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, sq]

/-- Uniform sublevel exponent sequence for `k`-term 1D Laurent polynomials. -/
def subExp : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => subExp (k + 1) / (2 * (1 + subExp (k + 1)))

theorem subExp_pos : ∀ k : ℕ, 0 < subExp k
  | 0 => by norm_num [subExp]
  | 1 => by norm_num [subExp]
  | k + 2 => by
    have hk := subExp_pos (k + 1)
    simp only [subExp]
    positivity

theorem subExp_le_one : ∀ k : ℕ, subExp k ≤ 1
  | 0 => by norm_num [subExp]
  | 1 => by norm_num [subExp]
  | k + 2 => by
    have hk := subExp_pos (k + 1)
    simp only [subExp]
    rw [div_le_one (by positivity)]
    linarith

/-- Uniform Lawton-type sublevel bound for `k`-term 1D Laurent polynomials, independent of degrees. -/
theorem sublevel_bound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (P : ℤ →₀ ℂ), P.support.card ≤ k → (∃ m ∈ P.support, 1 ≤ ‖P m‖) →
      ∀ δ : ℝ, 0 < δ → (volume {t : UnitAddCircle | ‖eval1 P t‖ ≤ δ}).toReal ≤ C * δ ^ (subExp k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun P hcard hmax _ _ => ?_⟩
    obtain ⟨m, hm, _⟩ := hmax
    have : 0 < P.support.card := Finset.card_pos.mpr ⟨m, hm⟩
    omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun P hcard hmax δ hδ => ?_⟩
      obtain ⟨m₀, hm₀, hm₀1⟩ := hmax
      have hsupp : P.support = {m₀} := by
        have h1 : P.support.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨m₀, hm₀⟩)
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, mem_singleton] at hm₀
        rw [ha, hm₀]
      have hconst : ∀ t : UnitAddCircle, 1 ≤ ‖eval1 P t‖ := by
        intro t
        have heq : eval1 P t = P m₀ * (AddCircle.fourier m₀ t : ℂ) := by
          unfold eval1; rw [Finsupp.sum, hsupp, sum_singleton]
        rw [heq, norm_mul]
        have hn1 : ‖(AddCircle.fourier m₀ t : ℂ)‖ = 1 := by simp [AddCircle.fourier_apply]
        rwa [hn1, mul_one]
      by_cases hδ1 : δ < 1
      · have hemp : {t : UnitAddCircle | ‖eval1 P t‖ ≤ δ} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          linarith [hconst t]
        rw [hemp, measure_empty, ENNReal.toReal_zero]
        positivity
      · push Not at hδ1
        calc
          (volume {t : UnitAddCircle | ‖eval1 P t‖ ≤ δ}).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := volume))
          _ ≤ 1 * δ ^ (subExp 1) := by
            simp [subExp]; exact hδ1
    | succ k' =>
      set n := k' + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      obtain ⟨C₀, hC₀pos, hIH⟩ := ih
      set β := subExp n
      have hβpos : 0 < β := subExp_pos n
      have hβle : β ≤ 1 := subExp_le_one n
      let C₁ : ℝ := 1 + C₀ * ((4 * (n : ℝ)) ^ β)
      let C : ℝ := max (2 ^ (subExp (n + 1))) (√C₁)
      refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun P hcard hmax δ hδ => ?_⟩
      obtain ⟨n₁, hn₁, hn₁1⟩ := hmax
      let P' : ℤ →₀ ℂ := P.mapDomain (fun m => m - n₁)
      have hcard' : P'.support.card ≤ n + 1 :=
        (Finset.card_le_card Finsupp.mapDomain_support).trans (Finset.card_image_le.trans hcard)
      have hP'0 : 1 ≤ ‖P' 0‖ := by
        have hsub : P' 0 = P n₁ := by
          have hinj : Function.Injective (fun m : ℤ => m - n₁) := sub_left_injective
          have := Finsupp.mapDomain_apply_of_injective hinj P n₁
          simpa [P', sub_self] using this
        rwa [hsub]
      have heval' : ∀ t, ‖eval1 P' t‖ = ‖eval1 P t‖ := fun t => eval1_shift n₁ P t
      let E : Set UnitAddCircle := {t | ‖eval1 P' t‖ ≤ δ}
      have hE_eq : {t : UnitAddCircle | ‖eval1 P t‖ ≤ δ} = E := by
        ext t; simp [E, heval']
      rw [hE_eq]
      have hEmeas : MeasurableSet E := measurableSet_le (eval1_cont P').norm.measurable measurable_const
      set α := (volume E).toReal
      have hαnn : 0 ≤ α := ENNReal.toReal_nonneg
      have hα1 : α ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := volume))
      by_cases hδ_big : 1 / 2 ≤ δ
      · calc
          α ≤ 1 := hα1
          _ = (2 : ℝ) ^ (subExp (n + 1)) * (1 / 2 : ℝ) ^ (subExp (n + 1)) := by
            rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
          _ ≤ C * δ ^ (subExp (n + 1)) := by
            apply mul_le_mul (le_max_left _ _) (rpow_le_rpow (by norm_num) hδ_big (subExp_pos _).le)
              (by positivity) (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
      push Not at hδ_big
      let S_rest := P'.support.erase 0
      have hSrest_card : S_rest.card ≤ n := by
        have h0mem : (0 : ℤ) ∈ P'.support :=
          Finsupp.mem_support_iff.mpr (fun hz => by rw [hz, norm_zero] at hP'0; linarith)
        have hce := Finset.card_erase_of_mem h0mem
        dsimp only [S_rest]
        omega
      by_cases hsmall : ∑ m ∈ S_rest, ‖P' m‖ ≤ 1 / 2
      · have hemp : E = ∅ := by
          ext t; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have h0mem : (0 : ℤ) ∈ P'.support :=
            Finsupp.mem_support_iff.mpr (fun hz => by rw [hz, norm_zero] at hP'0; linarith)
          have hde : eval1 P' t = P' 0 + ∑ m ∈ S_rest, P' m * (AddCircle.fourier m t : ℂ) := by
            unfold eval1; rw [Finsupp.sum, ← Finset.add_sum_erase _ _ h0mem]
            simp [S_rest, AddCircle.fourier_apply]
          have hrest : ‖∑ m ∈ S_rest, P' m * (AddCircle.fourier m t : ℂ)‖ ≤ 1 / 2 := by
            calc
              _ ≤ ∑ m ∈ S_rest, ‖P' m * (AddCircle.fourier m t : ℂ)‖ := norm_sum_le _ _
              _ = ∑ m ∈ S_rest, ‖P' m‖ := by
                apply Finset.sum_congr rfl; intro m _
                rw [norm_mul]; simp [AddCircle.fourier_apply]
              _ ≤ 1 / 2 := hsmall
          have htri : ‖P' 0‖ - ‖∑ m ∈ S_rest, P' m * (AddCircle.fourier m t : ℂ)‖ ≤ ‖eval1 P' t‖ := by
            rw [hde]
            have := norm_sub_norm_le (P' 0) (-(∑ m ∈ S_rest, P' m * (AddCircle.fourier m t : ℂ)))
            simpa [sub_neg_eq_add, norm_neg] using this
          linarith
        change (volume E).toReal ≤ _
        rw [hemp, measure_empty, ENNReal.toReal_zero]
        positivity
      push Not at hsmall
      have hSrest_ne : S_rest.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, sum_empty] at hsmall; norm_num at hsmall
      obtain ⟨m₀, hm₀, hm₀_ge⟩ : ∃ m₀ ∈ S_rest, 1 / (2 * (n : ℝ)) ≤ ‖P' m₀‖ := by
        by_contra hall; push Not at hall
        have hlt : ∑ m ∈ S_rest, ‖P' m‖ < (S_rest.card : ℝ) * (1 / (2 * (n : ℝ))) := by
          have := Finset.sum_lt_sum_of_nonempty hSrest_ne hall
          simpa [nsmul_eq_mul] using this
        have hle : (S_rest.card : ℝ) * (1 / (2 * (n : ℝ))) ≤ 1 / 2 := by
          have hcn : (S_rest.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSrest_card
          calc
            _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcn (by positivity)
            _ = 1 / 2 := by field_simp [hn_ne]
        linarith
      have hm₀_ne : m₀ ≠ 0 := (mem_erase.mp hm₀).1
      set η : ℝ := δ ^ (β / (1 + β))
      have hηpos : 0 < η := rpow_pos_of_pos hδ _
      let B : Set UnitAddCircle := {h | ‖(AddCircle.fourier m₀ h : ℂ) - 1‖ < η}
      have hBmeas : MeasurableSet B :=
        measurableSet_lt (((AddCircle.fourier m₀).continuous.sub continuous_const).norm.measurable)
          measurable_const
      have hgood : ∀ h : UnitAddCircle, h ∉ B →
          (volume {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E}).toReal ≤
            C₀ * ((4 * (n : ℝ)) ^ β) * (δ / η) ^ β := by
        intro h hhB
        have hchar_ge : η ≤ ‖(AddCircle.fourier m₀ h : ℂ) - 1‖ := by
          simpa [B] using hhB
        let Qh : ℤ →₀ ℂ := Finsupp.onFinset S_rest
          (fun m => if m ∈ S_rest then P' m * ((AddCircle.fourier m h : ℂ) - 1) else 0)
          (fun m hm => by by_contra hnot; simp [hnot] at hm)
        have hQh_supp : Qh.support ⊆ S_rest := by
          intro m hm
          rw [Finsupp.mem_support_iff] at hm
          by_contra hnot
          simp [Qh, hnot] at hm
        have hQh_eval : ∀ t : UnitAddCircle, eval1 Qh t = eval1 P' (t + h) - eval1 P' t := by
          intro t
          have h0mem : (0 : ℤ) ∈ P'.support :=
            Finsupp.mem_support_iff.mpr (fun hz => by rw [hz, norm_zero] at hP'0; linarith)
          have hP'split : ∀ y : UnitAddCircle,
              eval1 P' y = P' 0 + ∑ m ∈ S_rest, P' m * (AddCircle.fourier m y : ℂ) := by
            intro y; unfold eval1; rw [Finsupp.sum, ← Finset.add_sum_erase _ _ h0mem]
            simp [S_rest, AddCircle.fourier_apply]
          rw [hP'split (t + h), hP'split t]
          unfold eval1
          rw [Finsupp.sum_of_support_subset Qh hQh_supp (fun m c => c * (AddCircle.fourier m t : ℂ)) (by simp)]
          have hsub : (P' 0 + ∑ m ∈ S_rest, P' m * (AddCircle.fourier m (t + h) : ℂ)) -
              (P' 0 + ∑ m ∈ S_rest, P' m * (AddCircle.fourier m t : ℂ)) =
              ∑ m ∈ S_rest, P' m * ((AddCircle.fourier m h : ℂ) - 1) * (AddCircle.fourier m t : ℂ) := by
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro m _
            have hfa : (AddCircle.fourier m (t + h) : ℂ) =
                (AddCircle.fourier m t : ℂ) * (AddCircle.fourier m h : ℂ) := by
              simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
            rw [hfa]; ring
          rw [hsub]
          apply Finset.sum_congr rfl
          intro m hm
          simp [Qh, hm]
        let s_scale : ℝ := (2 * (n : ℝ)) / η
        have hspos : 0 < s_scale := by positivity
        let Qs : ℤ →₀ ℂ := (s_scale : ℂ) • Qh
        have hQs_card : Qs.support.card ≤ n := by
          have : Qs.support ⊆ Qh.support := Finsupp.support_smul
          exact (Finset.card_le_card (this.trans hQh_supp)).trans hSrest_card
        have hQs_max : ∃ m ∈ Qs.support, 1 ≤ ‖Qs m‖ := by
          have hnorm : 1 ≤ ‖Qs m₀‖ := by
            change 1 ≤ ‖(s_scale : ℂ) * Qh m₀‖
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
            have hQhm₀ : Qh m₀ = P' m₀ * ((AddCircle.fourier m₀ h : ℂ) - 1) := by simp [Qh, hm₀]
            rw [hQhm₀, norm_mul]
            have hprod : η / (2 * (n : ℝ)) ≤ ‖P' m₀‖ * ‖(AddCircle.fourier m₀ h : ℂ) - 1‖ := by
              have h1 := mul_le_mul hm₀_ge hchar_ge hηpos.le (norm_nonneg _)
              have h2 : η / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) * η := by ring
              linarith
            have hmul : s_scale * (η / (2 * (n : ℝ))) = 1 := by
              dsimp only [s_scale]
              field_simp [hn_ne, hηpos.ne']
            nlinarith [mul_le_mul_of_nonneg_left hprod hspos.le]
          refine ⟨m₀, Finsupp.mem_support_iff.mpr (fun hz => by rw [hz, norm_zero] at hnorm; linarith), hnorm⟩
        have hsimp : 2 * s_scale * δ = (4 * (n : ℝ)) * (δ / η) := by
          dsimp only [s_scale]; ring
        have hsub_set : {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E} ⊆
            {t : UnitAddCircle | ‖eval1 Qs t‖ ≤ (4 * (n : ℝ)) * (δ / η)} := by
          intro t ⟨ht1, ht2⟩
          change ‖eval1 Qs t‖ ≤ (4 * (n : ℝ)) * (δ / η)
          rw [← hsimp, show eval1 Qs t = (s_scale : ℂ) * eval1 Qh t from eval1_smul _ _ _,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos, hQh_eval]
          have ht1' : ‖eval1 P' t‖ ≤ δ := ht1
          have ht2' : ‖eval1 P' (t + h)‖ ≤ δ := ht2
          have htri : ‖eval1 P' (t + h) - eval1 P' t‖ ≤ 2 * δ :=
            (norm_sub_le _ _).trans (by linarith)
          nlinarith
        have hmeas_le : (volume {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E}).toReal ≤
            (volume {t : UnitAddCircle | ‖eval1 Qs t‖ ≤ (4 * (n : ℝ)) * (δ / η)}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_set)
        have hih := hIH Qs hQs_card hQs_max ((4 * (n : ℝ)) * (δ / η)) (by positivity)
        rw [mul_rpow (by positivity) (by positivity), ← mul_assoc] at hih
        exact hmeas_le.trans hih
      have hα2 : α ^ 2 ≤ η + C₀ * ((4 * (n : ℝ)) ^ β) * (δ / η) ^ β := by
        rw [← fubini_inter_sq hEmeas]
        let g (h : UnitAddCircle) : ℝ := (volume {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E}).toReal
        let M : ℝ := C₀ * ((4 * (n : ℝ)) ^ β) * (δ / η) ^ β
        have hpt : ∀ h : UnitAddCircle, g h ≤ B.indicator (fun _ => (1 : ℝ)) h + M := by
          intro h
          by_cases hh : h ∈ B
          · rw [Set.indicator_of_mem hh]
            have hg1 : g h ≤ 1 := by
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := volume))
            have hMnn : 0 ≤ M := by positivity
            linarith
          · rw [Set.indicator_of_notMem hh, zero_add]
            exact hgood h hh
        have hg_int : Integrable g volume := by
          let K (p : UnitAddCircle × UnitAddCircle) : ℝ :=
            E.indicator (fun _ => (1 : ℝ)) p.2 * E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1)
          have hg_eq : g = fun h => ∫ t, K (h, t) := by
            funext h
            have hset : {t : UnitAddCircle | t ∈ E ∧ t + h ∈ E} = E ∩ ((· + h) ⁻¹' E) := rfl
            have hms : MeasurableSet (E ∩ ((· + h) ⁻¹' E)) :=
              hEmeas.inter (hEmeas.preimage (continuous_add_const h).measurable)
            have hfun : (fun t => K (h, t)) = (E ∩ ((· + h) ⁻¹' E)).indicator (fun _ => (1 : ℝ)) := by
              funext t
              by_cases ht1 : t ∈ E <;> by_cases ht2 : t + h ∈ E <;> simp [K, ht1, ht2]
            rw [hfun, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
            rfl
          rw [hg_eq]
          apply Integrable.integral_prod_left (f := K)
          have h1 : Measurable (fun p : UnitAddCircle × UnitAddCircle => E.indicator (fun _ => (1 : ℝ)) p.2) :=
            (measurable_const.indicator hEmeas).comp measurable_snd
          have h2 : Measurable (fun p : UnitAddCircle × UnitAddCircle => E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1)) :=
            (measurable_const.indicator hEmeas).comp (measurable_snd.add measurable_fst)
          apply (integrable_const (1 : ℝ)).mono' (h1.mul h2).aestronglyMeasurable
          filter_upwards with p
          have hnn : 0 ≤ K p := mul_nonneg
            (Set.indicator_apply_nonneg (fun _ => zero_le_one))
            (Set.indicator_apply_nonneg (fun _ => zero_le_one))
          rw [Real.norm_eq_abs]
          change |K p| ≤ 1
          rw [abs_of_nonneg hnn]
          have hb1 : E.indicator (fun _ => (1 : ℝ)) p.2 ≤ 1 := by
            by_cases hp : p.2 ∈ E <;> simp [hp]
          have hb2 : E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1) ≤ 1 := by
            by_cases hp : p.2 + p.1 ∈ E <;> simp [hp]
          have h1nn : 0 ≤ E.indicator (fun _ => (1 : ℝ)) p.2 :=
            Set.indicator_apply_nonneg (fun _ => zero_le_one)
          change E.indicator (fun _ => (1 : ℝ)) p.2 * E.indicator (fun _ => (1 : ℝ)) (p.2 + p.1) ≤ 1
          nlinarith only [hb1, hb2, h1nn]
        have hrhs_int : Integrable (fun h => B.indicator (fun _ => (1 : ℝ)) h + M) volume :=
          ((integrable_const (1 : ℝ)).indicator hBmeas).add (integrable_const M)
        calc
          ∫ h, g h ≤ ∫ h, (B.indicator (fun _ => (1 : ℝ)) h + M) := integral_mono hg_int hrhs_int hpt
          _ = (∫ h, B.indicator (fun _ => (1 : ℝ)) h) + ∫ _ : UnitAddCircle, M :=
            integral_add ((integrable_const (1 : ℝ)).indicator hBmeas) (integrable_const M)
          _ = (volume B).toReal + M := by
            rw [integral_indicator hBmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
              integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
          _ ≤ η + M := add_le_add (char_sub_one_small hm₀_ne hηpos.le) le_rfl
      have hpow_eq : (δ / η) ^ β = η := by
        dsimp only [η]
        have hdiv : δ / δ ^ (β / (1 + β)) = δ ^ (1 - β / (1 + β)) := by
          conv_lhs => arg 1; rw [← rpow_one δ]
          rw [← rpow_sub hδ]
        rw [hdiv, ← rpow_mul hδ.le]
        congr 1
        have h1β : (1 : ℝ) + β ≠ 0 := by positivity
        field_simp [h1β]; ring
      rw [hpow_eq] at hα2
      have hα2' : α ^ 2 ≤ C₁ * δ ^ (β / (1 + β)) := by
        dsimp only [C₁, η] at hα2 ⊢
        linarith
      have hsqrt : α ≤ √C₁ * δ ^ (subExp (n + 1)) := by
        have hsub : subExp (n + 1) = (β / (1 + β)) / 2 := by
          change subExp (k' + 2) = _
          simp only [subExp, β, n]
          have h1β : (1 : ℝ) + subExp (k' + 1) ≠ 0 := by
            have := subExp_pos (k' + 1); linarith
          field_simp [h1β]
        have hsq_rhs : (√C₁ * δ ^ (subExp (n + 1))) ^ 2 = C₁ * δ ^ (β / (1 + β)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← rpow_natCast, ← rpow_mul hδ.le, hsub]
          congr 2; push_cast; ring
        have hrhs_nn : 0 ≤ √C₁ * δ ^ (subExp (n + 1)) := by positivity
        nlinarith [sq_nonneg (α - √C₁ * δ ^ (subExp (n + 1)))]
      exact hsqrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem integrable_tsum_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} (hg_meas : ∀ m, Measurable (g m))
    (hg_nn : ∀ m t, 0 ≤ g m t) (hg_int : ∀ m, Integrable (g m) μ)
    (hsum : Summable (fun m => ∫ t, g m t ∂μ))
    (hpoint : ∀ t, Summable (fun m => g m t)) :
    Integrable (fun t => ∑' m, g m t) μ := by
  have haesm : AEStronglyMeasurable (fun t => ∑' m, g m t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ m ∈ Finset.range N, g m t)
      (fun N => (Finset.measurable_sum _ fun m _ => hg_meas m).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => (hpoint t).hasSum.tendsto_sum_nat
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ t, ‖∑' m, g m t‖ₑ ∂μ ≤ ∑' m, ∫⁻ t, ‖g m t‖ₑ ∂μ := by
    calc
      ∫⁻ t, ‖∑' m, g m t‖ₑ ∂μ
        ≤ ∫⁻ t, ∑' m, ‖g m t‖ₑ ∂μ := by
          apply lintegral_mono
          intro t
          dsimp only
          have hnn : 0 ≤ ∑' m, g m t := tsum_nonneg (fun m => hg_nn m t)
          rw [Real.eNorm_eq_ofReal hnn]
          have heq : (∑' m, ‖g m t‖ₑ) = ∑' m, ENNReal.ofReal (g m t) := by
            congr 1; funext m; exact Real.eNorm_eq_ofReal (hg_nn m t)
          rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun m => hg_nn m t) (hpoint t)]
      _ = ∑' m, ∫⁻ t, ‖g m t‖ₑ ∂μ :=
          lintegral_tsum (fun m => (hg_meas m).eNorm.aemeasurable)
  refine hle.trans_lt ?_
  have hterm : ∀ m, ∫⁻ t, ‖g m t‖ₑ ∂μ = ENNReal.ofReal (∫ t, g m t ∂μ) := by
    intro m
    have h1 : (fun t => ‖g m t‖ₑ) = fun t => ENNReal.ofReal (g m t) := by
      funext t; exact Real.eNorm_eq_ofReal (hg_nn m t)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hg_int m) (Eventually.of_forall (hg_nn m))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg (hg_nn m)) hsum]
  exact ENNReal.ofReal_lt_top

private theorem dyadic_summable {C β : ℝ} (hβpos : 0 < β) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) := by
  have hq : exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (exp (-β)) ^ m) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := exp (-β))
      (by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hq)
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := exp (-β))
      (by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hq)
    have h3 := summable_geometric_of_lt_one (exp_pos _).le hq
    have hcomb : (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (exp (-β)) ^ m) =
        (fun m : ℕ => (m : ℝ) ^ 2 * (exp (-β)) ^ m + 2 * ((m : ℝ) ^ 1 * (exp (-β)) ^ m) + (exp (-β)) ^ m) := by
      funext m; ring
    rw [hcomb]
    exact (h1.add (h2.mul_left 2)).add h3
  have heq : (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) =
      (fun m : ℕ => C * (((m + 1 : ℝ) ^ 2) * (exp (-β)) ^ m)) := by
    funext m
    rw [← Real.exp_mul, ← Real.exp_natCast_mul]
    have : -(m : ℝ) * β = (m : ℝ) * (-β) := by ring
    rw [this]; ring
  rw [heq]
  exact hgeom.mul_left C

private theorem eval1_zero_null {C β : ℝ} (hCpos : 0 < C) (hβpos : 0 < β) (P : ℤ →₀ ℂ)
    (hsub : ∀ δ : ℝ, 0 < δ → (volume {t : UnitAddCircle | ‖eval1 P t‖ ≤ δ}).toReal ≤ C * δ ^ β) :
    volume {t : UnitAddCircle | ‖eval1 P t‖ = 0} = 0 := by
  have h0 : (volume {t : UnitAddCircle | ‖eval1 P t‖ = 0}).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    have hδ : ∃ δ : ℝ, 0 < δ ∧ C * δ ^ β ≤ ε := by
      refine ⟨(min 1 (ε / (2 * C))) ^ (1 / β), rpow_pos_of_pos (lt_min zero_lt_one (by positivity)) _, ?_⟩
      rw [← rpow_mul (le_of_lt (lt_min zero_lt_one (by positivity))),
        show (1 / β) * β = 1 by field_simp, rpow_one]
      have hle := min_le_right (1 : ℝ) (ε / (2 * C))
      have : C * (ε / (2 * C)) = ε / 2 := by field_simp
      nlinarith only [hCpos, hle, this, hε]
    obtain ⟨δ, hδpos, hδle⟩ := hδ
    have hsub0 : {t : UnitAddCircle | ‖eval1 P t‖ = 0} ⊆ {t : UnitAddCircle | ‖eval1 P t‖ ≤ δ} :=
      fun t ht => by simp only [Set.mem_ofPred_eq] at ht ⊢; linarith only [ht, hδpos]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub0)).trans
      ((hsub δ hδpos).trans hδle)
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)

/-- Uniform L² bound on `log ‖eval1 P t‖` depending only on the number of terms `k` and coefficient bound `L`. -/
theorem uniform_log_L2 (k : ℕ) (L : ℝ) (_hL : 1 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : ℤ →₀ ℂ), P.support.card ≤ k →
      (∃ m ∈ P.support, 1 ≤ ‖P m‖) → (∑ m ∈ P.support, ‖P m‖ ≤ L) →
      ∫ t : UnitAddCircle, (log ‖eval1 P t‖) ^ 2 ≤ M := by
  obtain ⟨C, hCpos, hsub⟩ := sublevel_bound k
  set β := subExp k
  have hβpos : 0 < β := subExp_pos k
  have hsumm : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) :=
    dyadic_summable hβpos
  refine ⟨(log L) ^ 2 + ∑' m : ℕ, ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β),
    add_nonneg (sq_nonneg _) (tsum_nonneg fun _ => by positivity),
    fun P hcard hmax hlen => ?_⟩
  have hle_L : ∀ t : UnitAddCircle, ‖eval1 P t‖ ≤ L := by
    intro t
    unfold eval1; rw [Finsupp.sum]
    calc
      _ ≤ ∑ m ∈ P.support, ‖P m * (AddCircle.fourier m t : ℂ)‖ := norm_sum_le _ _
      _ = ∑ m ∈ P.support, ‖P m‖ := by
        apply Finset.sum_congr rfl; intro m _; rw [norm_mul]; simp [AddCircle.fourier_apply]
      _ ≤ L := hlen
  have hzero_null : volume {t : UnitAddCircle | ‖eval1 P t‖ = 0} = 0 :=
    eval1_zero_null hCpos hβpos P (hsub P hcard hmax)
  let g (m : ℕ) (t : UnitAddCircle) : ℝ :=
    if exp (-((m + 1 : ℕ) : ℝ)) < ‖eval1 P t‖ ∧ ‖eval1 P t‖ ≤ exp (-(m : ℝ)) then ((m + 1 : ℝ) ^ 2) else 0
  have hg_nn : ∀ m t, 0 ≤ g m t := fun m t => by dsimp only [g]; split_ifs <;> positivity
  have hg_meas : ∀ m, Measurable (g m) := fun m =>
    Measurable.ite
      ((measurableSet_lt measurable_const (eval1_cont P).norm.measurable).inter
        (measurableSet_le (eval1_cont P).norm.measurable measurable_const))
      measurable_const measurable_const
  have hg_int : ∀ m, Integrable (g m) volume := fun m =>
    (integrable_const ((m + 1 : ℝ) ^ 2)).mono' (hg_meas m).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn m t)]
        dsimp only [g]; split_ifs
        · exact le_rfl
        · positivity)
  have hg_bound : ∀ m, ∫ t, g m t ≤ ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β) := by
    intro m
    let Sm : Set UnitAddCircle := {t | ‖eval1 P t‖ ≤ exp (-(m : ℝ))}
    have hSm : MeasurableSet Sm := measurableSet_le (eval1_cont P).norm.measurable measurable_const
    have hle : ∀ t, g m t ≤ Sm.indicator (fun _ => ((m + 1 : ℝ) ^ 2)) t := by
      intro t
      dsimp only [g]
      split_ifs with h1
      · rw [Set.indicator_of_mem h1.2]
      · exact Set.indicator_apply_nonneg (fun _ => sq_nonneg _)
    calc
      ∫ t, g m t ≤ ∫ t, Sm.indicator (fun _ => ((m + 1 : ℝ) ^ 2)) t :=
        integral_mono (hg_int m) ((integrable_const _).indicator hSm) hle
      _ = (volume Sm).toReal * ((m + 1 : ℝ) ^ 2) := by
        rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (C * (exp (-(m : ℝ))) ^ β) * ((m + 1 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hsub P hcard hmax (exp (-(m : ℝ))) (exp_pos _)) (sq_nonneg _)
      _ = ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β) := mul_comm _ _
  have hsum_int : Summable (fun m => ∫ t, g m t) :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg (hg_nn m)) hg_bound hsumm
  have hsum_norm : Summable (fun m => ∫ t, ‖g m t‖) := by
    have heq : (fun m => ∫ t, ‖g m t‖) = fun m => ∫ t, g m t := by
      funext m; congr 1; funext t; rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn m t)]
    rw [heq]; exact hsum_int
  have hpoint : ∀ t, Summable (fun m => g m t) := by
    intro t
    by_cases hpos : 0 < ‖eval1 P t‖
    · by_cases hlt1 : ‖eval1 P t‖ ≤ 1
      · let m : ℕ := Int.toNat ⌊-log ‖eval1 P t‖⌋
        have hfloor : (m : ℝ) ≤ -log ‖eval1 P t‖ ∧ -log ‖eval1 P t‖ < (m : ℝ) + 1 := by
          have hnn : 0 ≤ ⌊-log ‖eval1 P t‖⌋ := Int.floor_nonneg.mpr (by linarith only [Real.log_nonpos hpos.le hlt1])
          have hcast : (m : ℝ) = (⌊-log ‖eval1 P t‖⌋ : ℝ) := by
            dsimp only [m]; exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        apply summable_of_ne_finset_zero (s := {m})
        intro j hj
        simp only [mem_singleton] at hj
        dsimp only [g]
        apply ite_eq_right
        rintro ⟨h1, h2⟩
        have h1' : -((j + 1 : ℕ) : ℝ) < log ‖eval1 P t‖ := by
          have := Real.log_lt_log (exp_pos _) h1; rwa [Real.log_exp] at this
        have h2' : log ‖eval1 P t‖ ≤ -(j : ℝ) := by
          have := Real.log_le_log hpos h2; rwa [Real.log_exp] at this
        push_cast at h1'
        have hj1 : j < m + 1 := by exact_mod_cast (by linarith only [h2', hfloor.2] : (j : ℝ) < (m : ℝ) + 1)
        have hm1 : m < j + 1 := by exact_mod_cast (by linarith only [h1', hfloor.1] : (m : ℝ) < (j : ℝ) + 1)
        exact hj (by omega)
      · push Not at hlt1
        apply summable_of_ne_finset_zero (s := ∅)
        intro j _
        dsimp only [g]
        apply ite_eq_right
        rintro ⟨_, h2⟩
        have : exp (-(j : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg j))
        linarith only [h2, this, hlt1]
    · have hz : ‖eval1 P t‖ = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg _)
      apply summable_of_ne_finset_zero (s := ∅)
      intro j _
      dsimp only [g]
      apply ite_eq_right
      rintro ⟨h1, _⟩
      linarith only [h1, hz, exp_pos (-((j + 1 : ℕ) : ℝ))]
  have htsum_int : Integrable (fun t => ∑' m, g m t) volume :=
    integrable_tsum_nonneg hg_meas hg_nn hg_int hsum_int hpoint
  have hpt : ∀ᵐ t ∂volume, (log ‖eval1 P t‖) ^ 2 ≤ (log L) ^ 2 + ∑' m, g m t := by
    have hae : ∀ᵐ t ∂volume, ‖eval1 P t‖ ≠ 0 := by
      rw [ae_iff]; simpa using hzero_null
    filter_upwards [hae] with t ht
    have hpos : 0 < ‖eval1 P t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
    by_cases hge1 : 1 ≤ ‖eval1 P t‖
    · have hlog_le : 0 ≤ log ‖eval1 P t‖ ∧ log ‖eval1 P t‖ ≤ log L :=
        ⟨Real.log_nonneg hge1, Real.log_le_log hpos (hle_L t)⟩
      have hsq : (log ‖eval1 P t‖) ^ 2 ≤ (log L) ^ 2 := by nlinarith only [hlog_le.1, hlog_le.2]
      have hts_nn : 0 ≤ ∑' m, g m t := tsum_nonneg (fun m => hg_nn m t)
      linarith only [hsq, hts_nn]
    · push Not at hge1
      have hneg : log ‖eval1 P t‖ < 0 := Real.log_neg hpos hge1
      let m : ℕ := Int.toNat ⌊-log ‖eval1 P t‖⌋
      have hfloor : (m : ℝ) ≤ -log ‖eval1 P t‖ ∧ -log ‖eval1 P t‖ < (m : ℝ) + 1 := by
        have hnn : 0 ≤ ⌊-log ‖eval1 P t‖⌋ := Int.floor_nonneg.mpr (by linarith only [hneg])
        have hcast : (m : ℝ) = (⌊-log ‖eval1 P t‖⌋ : ℝ) := by
          dsimp only [m]; exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]
        exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have hgm : g m t = (m + 1 : ℝ) ^ 2 := by
        dsimp only [g]
        have h1 : exp (-((m + 1 : ℕ) : ℝ)) < ‖eval1 P t‖ := by
          rw [← Real.exp_log hpos]; apply Real.exp_lt_exp.mpr; push_cast; linarith only [hfloor.2]
        have h2 : ‖eval1 P t‖ ≤ exp (-(m : ℝ)) := by
          rw [← Real.exp_log hpos]; apply Real.exp_le_exp.mpr; linarith only [hfloor.1]
        exact ite_eq_left ⟨h1, h2⟩
      have hle_ts : (m + 1 : ℝ) ^ 2 ≤ ∑' j, g j t := by
        rw [← hgm]
        exact (hpoint t).le_tsum m (fun j _ => hg_nn j t)
      have hsq : (log ‖eval1 P t‖) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := by nlinarith only [hneg, hfloor.2]
      linarith only [hsq, hle_ts, sq_nonneg (log L)]
  have hlog_int : Integrable (fun t => (log ‖eval1 P t‖) ^ 2) volume := by
    apply ((integrable_const ((log L) ^ 2)).add htsum_int).mono'
      ((eval1_cont P).norm.measurable.log.pow_const 2).aestronglyMeasurable
    filter_upwards [hpt] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hstep1 : ∫ t, (log ‖eval1 P t‖) ^ 2 ≤ ∫ t, ((log L) ^ 2 + ∑' m, g m t) :=
    integral_mono_ae hlog_int ((integrable_const _).add htsum_int) hpt
  have hstep2 : ∫ t, ((log L) ^ 2 + ∑' m, g m t) = (log L) ^ 2 + ∫ t, ∑' m, g m t := by
    rw [integral_add (integrable_const _) htsum_int, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hstep3 : ∫ t, ∑' m, g m t = ∑' m, ∫ t, g m t :=
    (integral_tsum_of_summable_integral_norm hg_int hsum_norm).symm
  have hstep4 : ∑' m : ℕ, ∫ t, g m t ≤ ∑' m : ℕ, ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β) :=
    Summable.tsum_le_tsum hg_bound hsum_int hsumm
  linarith only [hstep1, hstep2, hstep3, hstep4]

end Manuscript.D26
