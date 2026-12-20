module

public import Boyd.Specialization.SublevelSets
public import Boyd.Statement

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate Polynomial
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- Dual map `UnitAddCircle → Torus s` induced by a character homomorphism `ψ : Index s →+ ℤ`. -/
def dualMap {s : ℕ} (ψ : Index s →+ ℤ) (t : UnitAddCircle) : Torus s :=
  fun j => ψ (toLex (Pi.single j 1)) • t

theorem dualMap_cont {s : ℕ} (ψ : Index s →+ ℤ) : Continuous (dualMap ψ) :=
  continuous_pi fun j => continuous_zsmul (ψ (toLex (Pi.single j 1)))

theorem index_eq_sum_single {s : ℕ} (v : Index s) :
    v = ∑ j : Fin s, ofLex v j • toLex (Pi.single j (1 : ℤ)) := by
  have hsum : ∀ S : Finset (Fin s),
      ofLex (∑ j ∈ S, ofLex v j • toLex (Pi.single j (1 : ℤ))) =
        ∑ j ∈ S, ofLex v j • Pi.single j (1 : ℤ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ofLex_add, ih]
      rfl
  apply ofLex.injective
  rw [hsum]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem charF_dualMap {s : ℕ} (ψ : Index s →+ ℤ) (v : Index s) (t : UnitAddCircle) :
    charF v (dualMap ψ t) = (AddCircle.fourier (ψ v) t : ℂ) := by
  have hv : ψ v = ∑ j : Fin s, ofLex v j * ψ (toLex (Pi.single j 1)) := by
    conv_lhs => rw [index_eq_sum_single v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  rw [hv]
  change (∏ j : Fin s, (AddCircle.fourier (ofLex v j) (ψ (toLex (Pi.single j 1)) • t) : ℂ)) = _
  have hprod : ∀ S : Finset (Fin s),
      (∏ j ∈ S, (AddCircle.toCircle (ofLex v j • (ψ (toLex (Pi.single j 1)) • t)) : ℂ)) =
        (AddCircle.toCircle ((∑ j ∈ S, ofLex v j * ψ (toLex (Pi.single j 1))) • t) : ℂ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [AddCircle.toCircle_zero]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, add_smul, AddCircle.toCircle_add,
        Circle.coe_mul, mul_smul]
  simpa only [AddCircle.fourier_apply] using hprod Finset.univ

/-- Convert a 1D integer Laurent polynomial to a complex finitely supported function on `ℤ`. -/
def laurentToComplex (Q : LaurentPolynomial ℤ) : ℤ →₀ ℂ :=
  Q.coeff.mapRange (fun z : ℤ => (z : ℂ)) (by simp)

/-- Specialize a multivariate integer Laurent polynomial along `ψ : Index s →+ ℤ` to `ℤ →₀ ℂ`. -/
def spec1 {s : ℕ} (ψ : Index s →+ ℤ) (P : Laurent (Index s)) : ℤ →₀ ℂ :=
  laurentToComplex (AddMonoidAlgebra.mapDomain ψ P)

theorem eval1_spec1 {s : ℕ} (ψ : Index s →+ ℤ) (P : Laurent (Index s)) (t : UnitAddCircle) :
    eval1 (spec1 ψ P) t = torusEval P (dualMap ψ t) := by
  unfold eval1 spec1 laurentToComplex torusEval
  rw [Finsupp.sum_mapRange_index (by simp)]
  change (Finsupp.mapDomain ψ P.coeff).sum (fun m c => (c : ℂ) * (AddCircle.fourier m t : ℂ)) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  rw [_root_.sum_apply]
  change ∑ v ∈ P.coeff.support, (P.coeff v : ℂ) * (AddCircle.fourier (ψ v) t : ℂ) = _
  apply Finset.sum_congr rfl
  intro v _
  change (P.coeff v : ℂ) * (AddCircle.fourier (ψ v) t : ℂ) = (P.coeff v : ℂ) * charF v (dualMap ψ t)
  rw [charF_dualMap]

theorem integral_fourier_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t : UnitAddCircle, (AddCircle.fourier m t : ℂ) = 0 := by
  let a : UnitAddCircle := ((1 / (2 * (m : ℝ)) : ℝ) : UnitAddCircle)
  have hshift : ∀ t : UnitAddCircle,
      (AddCircle.fourier m (t + a) : ℂ) = -(AddCircle.fourier m t : ℂ) := by
    intro t
    rw [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      AddCircle.fourier_apply]
    have ha : (AddCircle.toCircle (m • a) : ℂ) = -1 := by
      change (AddCircle.toCircle (m • ((1 / (2 * (m : ℝ)) : ℝ) : UnitAddCircle)) : ℂ) = -1
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [show (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hmR],
        AddCircle.toCircle_apply_mk, Circle.coe_exp]
      have harg : ((2 * π / 1 * (1 / 2) : ℝ) : ℂ) * Complex.I = (π : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [ha]; ring
  have heq : (∫ t : UnitAddCircle, (AddCircle.fourier m t : ℂ)) =
      -(∫ t : UnitAddCircle, (AddCircle.fourier m t : ℂ)) := by
    conv_lhs => rw [← integral_add_right_eq_self (fun t : UnitAddCircle => (AddCircle.fourier m t : ℂ)) a]
    simp_rw [hshift, integral_neg]
  have h2 : (2 : ℂ) * (∫ t : UnitAddCircle, (AddCircle.fourier m t : ℂ)) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Weyl equidistribution for continuous functions on `Torus s` along relation-avoiding maps `ψ`. -/
theorem weyl_equidist {s : ℕ} {ψ : ℕ → (Index s →+ ℤ)}
    (hav : ∀ v : Index s, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0) (F : Trig s) :
    Tendsto (fun k => ∫ t : UnitAddCircle, F (dualMap (ψ k) t)) atTop (𝓝 (∫ x : Torus s, F x)) := by
  let S := Submodule.span ℂ (Set.range (mFourier (d := Fin s)))
  have hcont_int : ∀ (G : Trig s) (k : ℕ), Integrable (fun t => G (dualMap (ψ k) t)) volume :=
    fun G k => (G.continuous.comp (dualMap_cont (ψ k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have base : ∀ G ∈ S, Tendsto (fun k => ∫ t : UnitAddCircle, G (dualMap (ψ k) t))
      atTop (𝓝 (∫ x : Torus s, G x)) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hmem =>
      obtain ⟨m, rfl⟩ := hmem
      change Tendsto (fun k => ∫ t : UnitAddCircle, charF (toLex m) (dualMap (ψ k) t))
        atTop (𝓝 (∫ x : Torus s, charF (toLex m) x))
      by_cases hm : toLex m = 0
      · rw [hm]
        simp only [char_zero, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
        exact tendsto_const_nhds
      · have htor : ∫ x : Torus s, charF (toLex m) x = 0 := by
          rw [← cf_zero, cf_char, ite_eq_right (Ne.symm hm)]
        rw [htor]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hav (toLex m) hm] with k hk
        simp_rw [charF_dualMap]
        exact (integral_fourier_eq_zero hk).symm
    | zero =>
      simp only [zero_apply, integral_zero]
      exact tendsto_const_nhds
    | add G₁ G₂ _ _ h1 h2 =>
      have hL : ∀ k, (∫ t : UnitAddCircle, (G₁ + G₂) (dualMap (ψ k) t)) =
          (∫ t : UnitAddCircle, G₁ (dualMap (ψ k) t)) + ∫ t : UnitAddCircle, G₂ (dualMap (ψ k) t) :=
        fun k => integral_add (hcont_int G₁ k) (hcont_int G₂ k)
      have hR : (∫ x : Torus s, (G₁ + G₂) x) = (∫ x : Torus s, G₁ x) + ∫ x : Torus s, G₂ x :=
        integral_add (integrable_trig G₁) (integrable_trig G₂)
      simp_rw [hL, hR]
      exact h1.add h2
    | smul c G _ hG =>
      have hL : ∀ k, (∫ t : UnitAddCircle, (c • G) (dualMap (ψ k) t)) =
          c * ∫ t : UnitAddCircle, G (dualMap (ψ k) t) :=
        fun k => integral_const_mul c (fun t => G (dualMap (ψ k) t))
      have hR : (∫ x : Torus s, (c • G) x) = c * ∫ x : Torus s, G x :=
        integral_const_mul c (fun x => G x)
      simp_rw [hL, hR]
      exact hG.const_mul c
  have hd : F ∈ closure (S : Set (Trig s)) := by
    rw [← Submodule.topologicalClosure_coe]
    unfold S
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
  have hFG' : ∀ x : Torus s, ‖F x - G x‖ ≤ ε / 3 := fun x => by
    have hle : ‖(F - G) x‖ ≤ ‖F - G‖ := ContinuousMap.norm_coe_le_norm (F - G) x
    rw [dist_eq_norm] at hFG
    exact hle.trans hFG.le
  filter_upwards [Metric.tendsto_nhds.mp (base G hG) (ε / 3) (by positivity)] with k hk
  have h1 : ‖(∫ t, F (dualMap (ψ k) t)) - ∫ t, G (dualMap (ψ k) t)‖ ≤ ε / 3 := by
    rw [← integral_sub (hcont_int F k) (hcont_int G k)]
    calc
      ‖∫ t, (F (dualMap (ψ k) t) - G (dualMap (ψ k) t))‖
        ≤ ∫ t, ‖F (dualMap (ψ k) t) - G (dualMap (ψ k) t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitAddCircle, (ε / 3) :=
        integral_mono ((hcont_int F k).sub (hcont_int G k)).norm (integrable_const _)
          (fun t => hFG' (dualMap (ψ k) t))
      _ = ε / 3 := by
        rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  have h2 : ‖(∫ x, F x) - ∫ x, G x‖ ≤ ε / 3 := by
    rw [← integral_sub (integrable_trig F) (integrable_trig G)]
    calc
      ‖∫ x, (F x - G x)‖ ≤ ∫ x, ‖F x - G x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Torus s, (ε / 3) :=
        integral_mono ((integrable_trig F).sub (integrable_trig G)).norm (integrable_const _) hFG'
      _ = ε / 3 := by
        rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [dist_eq_norm] at hk ⊢
  have htri : (∫ t, F (dualMap (ψ k) t)) - ∫ x, F x =
      ((∫ t, F (dualMap (ψ k) t)) - ∫ t, G (dualMap (ψ k) t)) +
        ((∫ t, G (dualMap (ψ k) t)) - ∫ x, G x) + ((∫ x, G x) - ∫ x, F x) := by ring
  rw [htri]
  have h2' : ‖(∫ x, G x) - ∫ x, F x‖ ≤ ε / 3 := by rwa [norm_sub_rev]
  calc
    _ ≤ ‖((∫ t, F (dualMap (ψ k) t)) - ∫ t, G (dualMap (ψ k) t)) +
          ((∫ t, G (dualMap (ψ k) t)) - ∫ x, G x)‖ + ‖(∫ x, G x) - ∫ x, F x‖ := norm_add_le _ _
    _ ≤ ‖(∫ t, F (dualMap (ψ k) t)) - ∫ t, G (dualMap (ψ k) t)‖ +
          ‖(∫ t, G (dualMap (ψ k) t)) - ∫ x, G x‖ + ‖(∫ x, G x) - ∫ x, F x‖ := by
      linarith [norm_add_le ((∫ t, F (dualMap (ψ k) t)) - ∫ t, G (dualMap (ψ k) t))
        ((∫ t, G (dualMap (ψ k) t)) - ∫ x, G x)]
    _ < ε := by linarith

/-- Real-valued Weyl equidistribution on `Torus s`. -/
theorem weyl_equidist_real {s : ℕ} {ψ : ℕ → (Index s →+ ℤ)}
    (hav : ∀ v : Index s, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0) (F : C(Torus s, ℝ)) :
    Tendsto (fun k => ∫ t : UnitAddCircle, F (dualMap (ψ k) t)) atTop (𝓝 (∫ x : Torus s, F x)) := by
  let Fc : Trig s := ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  have h := (Complex.continuous_re.continuousAt.tendsto).comp (weyl_equidist hav Fc)
  have hL : ∀ k, (∫ t : UnitAddCircle, Fc (dualMap (ψ k) t)).re =
      ∫ t : UnitAddCircle, F (dualMap (ψ k) t) := fun k => by
    have hEq : (fun t : UnitAddCircle => Fc (dualMap (ψ k) t)) =
        fun t => (RCLike.ofReal (K := ℂ)) (F (dualMap (ψ k) t)) := rfl
    rw [hEq, integral_ofReal]
    exact Complex.ofReal_re _
  have hR : (∫ x : Torus s, Fc x).re = ∫ x : Torus s, F x := by
    have hEq : (fun x : Torus s => Fc x) = fun x => (RCLike.ofReal (K := ℂ)) (F x) := rfl
    rw [hEq, integral_ofReal]
    exact Complex.ofReal_re _
  rw [hR] at h
  exact h.congr (fun k => by simp only [Function.comp_apply, hL])

private def truncLog (lam r : ℝ) : ℝ := log (max (exp (-lam)) r)

private theorem truncLog_sub_bounds {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 ≤ truncLog lam r - log r ∧ truncLog lam r - log r ≤ (log r) ^ 2 / lam := by
  unfold truncLog
  by_cases h : exp (-lam) ≤ r
  · rw [max_eq_right h, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · push Not at h
    rw [max_eq_left h.le, Real.log_exp]
    have hlog : log r < -lam := by
      have := Real.log_lt_log hr h
      rwa [Real.log_exp] at this
    refine ⟨by linarith, ?_⟩
    rw [le_div_iff₀ hlam]
    nlinarith

private theorem abs_truncLog_le {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    |truncLog lam r| ≤ |log r| := by
  unfold truncLog
  by_cases h : exp (-lam) ≤ r
  · rw [max_eq_right h]
  · push Not at h
    rw [max_eq_left h.le, Real.log_exp]
    have hlog : log r < -lam := by
      have := Real.log_lt_log hr h
      rwa [Real.log_exp] at this
    rw [abs_neg, abs_of_pos hlam, abs_of_neg (by linarith)]
    linarith

private theorem dyadic_summable_bl {C β : ℝ} (hβpos : 0 < β) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) := by
  have hq : exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (exp (-β)) ^ m) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := exp (-β))
      (by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hq)
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := exp (-β))
      (by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hq)
    have h3 := summable_geometric_of_lt_one (exp_pos _).le hq
    have hc : (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (exp (-β)) ^ m) =
        (fun m : ℕ => (m : ℝ) ^ 2 * (exp (-β)) ^ m +
          2 * ((m : ℝ) ^ 1 * (exp (-β)) ^ m) + (exp (-β)) ^ m) := by
      funext m; ring
    rw [hc]; exact (h1.add (h2.mul_left 2)).add h3
  have heq : (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) =
      (fun m : ℕ => C * (((m + 1 : ℝ) ^ 2) * (exp (-β)) ^ m)) := by
    funext m; rw [← Real.exp_mul, ← Real.exp_natCast_mul]
    rw [show -(m : ℝ) * β = (m : ℝ) * (-β) by ring]; ring
  rw [heq]; exact hgeom.mul_left C

/-- Boyd–Lawton specialization theorem for multivariate integer Laurent polynomials. -/
theorem boyd_lawton {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {ψ : ℕ → (Index s →+ ℤ)} (hav : ∀ v : Index s, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0) :
    Tendsto (fun k => ∫ t : UnitAddCircle, log ‖torusEval P (dualMap (ψ k) t)‖)
      atTop (𝓝 (logMeasure P)) := by
  have hPcoeff : P.coeff ≠ 0 := fun hz => hP (by ext v; simp [hz])
  have hinj_ev : ∀ᶠ k in atTop, Set.InjOn (ψ k) (P.coeff.support : Set (Index s)) := by
    have hpair : ∀ᶠ k in atTop, ∀ u ∈ (P.coeff.support : Set (Index s)),
        ∀ v ∈ (P.coeff.support : Set (Index s)), ψ k u = ψ k v → u = v := by
      rw [eventually_all_finite P.coeff.support.finite_toSet]
      intro u _
      rw [eventually_all_finite P.coeff.support.finite_toSet]
      intro v _
      by_cases huv : u = v
      · exact Eventually.of_forall fun _ _ => huv
      · filter_upwards [hav (u - v) (sub_ne_zero.mpr huv)] with k hk heq
        rw [map_sub, heq, sub_self] at hk
        exact (hk rfl).elim
    exact hpair.mono fun _ hk _ hu _ hv => hk _ hu _ hv
  set L : ℝ := max 1 (length P.coeff)
  obtain ⟨M, hMnn, hL2⟩ := uniform_log_L2 P.coeff.support.card L (le_max_left _ _)
  have hP_ne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hPcoeff
  obtain ⟨v₀, hv₀⟩ := hP_ne
  have hL2_ev : ∀ᶠ k in atTop,
      (∫ t : UnitAddCircle, (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2) ≤ M ∧
      Integrable (fun t : UnitAddCircle => log ‖torusEval P (dualMap (ψ k) t)‖) volume ∧
      Integrable (fun t : UnitAddCircle => (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2) volume ∧
      (∀ᵐ t ∂volume, 0 < ‖torusEval P (dualMap (ψ k) t)‖) := by
    filter_upwards [hinj_ev] with k hkinj
    let Q := spec1 (ψ k) P
    have hQsupp : Q.support ⊆ P.coeff.support.image (ψ k) := by
      intro m hm
      have h1 : m ∈ (Finsupp.mapDomain (ψ k) P.coeff).support := by
        rw [Finsupp.mem_support_iff] at hm ⊢
        intro hz
        apply hm
        simp [Q, spec1, laurentToComplex, hz]
      exact Finsupp.mapDomain_support h1
    have hQcard : Q.support.card ≤ P.coeff.support.card :=
      (Finset.card_le_card hQsupp).trans Finset.card_image_le
    have hQval : ∀ v ∈ P.coeff.support, Q (ψ k v) = (P.coeff v : ℂ) := by
      intro v hv
      change ((Finsupp.mapDomain (ψ k) P.coeff (ψ k v) : ℤ) : ℂ) = (P.coeff v : ℂ)
      congr 1
      rw [Finsupp.mapDomain_apply_eq_sum]
      have hv' : v ∈ P.coeff.support.filter (fun i => ψ k i = ψ k v) :=
        Finset.mem_filter.mpr ⟨hv, rfl⟩
      apply Finset.sum_eq_single_of_mem v hv'
      intro u hu hne
      have hu' := Finset.mem_filter.mp hu
      exact (hne (hkinj hu'.1 hv hu'.2)).elim
    have hQmax : ∃ m ∈ Q.support, 1 ≤ ‖Q m‖ := by
      have hv₀ne : P.coeff v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
      have h1 : 1 ≤ |P.coeff v₀| := Int.one_le_abs hv₀ne
      refine ⟨ψ k v₀, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, hQval v₀ hv₀]
        exact_mod_cast hv₀ne
      · rw [hQval v₀ hv₀, Complex.norm_intCast]
        exact_mod_cast h1
    have hQlen : ∑ m ∈ Q.support, ‖Q m‖ ≤ L := by
      calc
        ∑ m ∈ Q.support, ‖Q m‖ ≤ ∑ m ∈ P.coeff.support.image (ψ k), ‖Q m‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hQsupp (fun _ _ _ => norm_nonneg _)
        _ = ∑ v ∈ P.coeff.support, ‖Q (ψ k v)‖ := Finset.sum_image hkinj
        _ = ∑ v ∈ P.coeff.support, |(P.coeff v : ℝ)| := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hQval v hv, Complex.norm_intCast]
        _ = length P.coeff := rfl
        _ ≤ L := le_max_right _ _
    have hbd := hL2 Q hQcard hQmax hQlen
    have hev_eq : ∀ t, ‖eval1 Q t‖ = ‖torusEval P (dualMap (ψ k) t)‖ := fun t => by
      rw [eval1_spec1]
    simp_rw [hev_eq] at hbd
    obtain ⟨C, hCpos, hsub⟩ := sublevel_bound P.coeff.support.card
    have hnull : volume {t : UnitAddCircle | ‖torusEval P (dualMap (ψ k) t)‖ = 0} = 0 := by
      have h0 : (volume {t : UnitAddCircle | ‖torusEval P (dualMap (ψ k) t)‖ = 0}).toReal = 0 := by
        apply le_antisymm _ ENNReal.toReal_nonneg
        apply le_of_forall_pos_le_add
        intro ε hε
        rw [zero_add]
        set β := subExp P.coeff.support.card
        have hβpos : 0 < β := subExp_pos _
        set δ := (min 1 (ε / (2 * C))) ^ (1 / β)
        have hδpos : 0 < δ := rpow_pos_of_pos (lt_min zero_lt_one (by positivity)) _
        have hδle : C * δ ^ β ≤ ε := by
          dsimp only [δ]
          rw [← rpow_mul (le_of_lt (lt_min zero_lt_one (by positivity))),
            show (1 / β) * β = 1 by field_simp, rpow_one]
          have hle := min_le_right (1 : ℝ) (ε / (2 * C))
          have : C * (ε / (2 * C)) = ε / 2 := by field_simp
          nlinarith only [hCpos, hle, this, hε]
        have hsub0 : {t : UnitAddCircle | ‖torusEval P (dualMap (ψ k) t)‖ = 0} ⊆
            {t : UnitAddCircle | ‖eval1 Q t‖ ≤ δ} :=
          fun t ht => by simp only [Set.mem_ofPred_eq] at ht ⊢; rw [hev_eq]; linarith only [ht, hδpos]
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub0)).trans
          ((hsub Q hQcard hQmax δ hδpos).trans hδle)
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    have hae_pos : ∀ᵐ t ∂volume, 0 < ‖torusEval P (dualMap (ψ k) t)‖ := by
      have hae : ∀ᵐ t ∂volume, ‖torusEval P (dualMap (ψ k) t)‖ ≠ 0 := by
        rw [ae_iff]; simpa using hnull
      exact hae.mono fun t ht => lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
    have hlog2_int : Integrable (fun t => (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2) volume := by
      have hmeas : Measurable (fun t : UnitAddCircle => (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2) :=
        ((torusEval P).continuous.comp (dualMap_cont (ψ k))).norm.measurable.log.pow_const 2
      have hle_L : ∀ t, ‖torusEval P (dualMap (ψ k) t)‖ ≤ L := fun t =>
        (value_length P _).trans (le_max_right _ _)
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      set β := subExp P.coeff.support.card
      have hβpos : 0 < β := subExp_pos _
      let Eset (m : ℕ) : Set UnitAddCircle := {t | ‖eval1 Q t‖ ≤ exp (-(m : ℝ))}
      have hEmeas : ∀ m, MeasurableSet (Eset m) := fun m =>
        measurableSet_le (eval1_cont Q).norm.measurable measurable_const
      have hpt_en : ∀ᵐ t ∂volume, ‖(log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2‖ₑ ≤
          ENNReal.ofReal ((log L) ^ 2) +
            ∑' m : ℕ, (Eset m).indicator (fun _ => ENNReal.ofReal ((m + 1 : ℝ) ^ 2)) t := by
        filter_upwards [hae_pos] with t hpos
        rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
        by_cases hge1 : 1 ≤ ‖torusEval P (dualMap (ψ k) t)‖
        · have hsq : (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2 ≤ (log L) ^ 2 := by
            have h1 := Real.log_nonneg hge1
            have h2 := Real.log_le_log hpos (hle_L t)
            nlinarith only [h1, h2]
          exact (ENNReal.ofReal_le_ofReal hsq).trans le_self_add
        · push Not at hge1
          have hneg : log ‖torusEval P (dualMap (ψ k) t)‖ < 0 := Real.log_neg hpos hge1
          let m : ℕ := Int.toNat ⌊-log ‖torusEval P (dualMap (ψ k) t)‖⌋
          have hfloor : (m : ℝ) ≤ -log ‖torusEval P (dualMap (ψ k) t)‖ ∧
              -log ‖torusEval P (dualMap (ψ k) t)‖ < (m : ℝ) + 1 := by
            have hnn : 0 ≤ ⌊-log ‖torusEval P (dualMap (ψ k) t)‖⌋ :=
              Int.floor_nonneg.mpr (by linarith only [hneg])
            have hcast : (m : ℝ) = (⌊-log ‖torusEval P (dualMap (ψ k) t)‖⌋ : ℝ) := by
              dsimp only [m]; exact_mod_cast Int.toNat_of_nonneg hnn
            rw [hcast]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
          have hmem : t ∈ Eset m := by
            change ‖eval1 Q t‖ ≤ exp (-(m : ℝ))
            rw [hev_eq, ← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr (by linarith only [hfloor.1])
          have hsq : (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := by
            nlinarith only [hneg, hfloor.2]
          calc
            ENNReal.ofReal ((log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2)
              ≤ ENNReal.ofReal ((m + 1 : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hsq
            _ = (Eset m).indicator (fun _ => ENNReal.ofReal ((m + 1 : ℝ) ^ 2)) t := by
              rw [Set.indicator_of_mem hmem]
            _ ≤ ∑' j : ℕ, (Eset j).indicator (fun _ => ENNReal.ofReal ((j + 1 : ℝ) ^ 2)) t :=
              le_tsum (fun j : ℕ => (Eset j).indicator (fun _ => ENNReal.ofReal ((j + 1 : ℝ) ^ 2)) t) m
            _ ≤ _ := le_add_self
      calc
        ∫⁻ t, ‖(log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2‖ₑ
          ≤ ∫⁻ t, (ENNReal.ofReal ((log L) ^ 2) +
              ∑' m : ℕ, (Eset m).indicator (fun _ => ENNReal.ofReal ((m + 1 : ℝ) ^ 2)) t) :=
            lintegral_mono_ae hpt_en
        _ = ENNReal.ofReal ((log L) ^ 2) +
              ∑' m : ℕ, ENNReal.ofReal ((m + 1 : ℝ) ^ 2) * volume (Eset m) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_tsum (fun m => (measurable_const.indicator (hEmeas m)).aemeasurable)]
            congr 1
            apply tsum_congr
            intro m
            rw [lintegral_indicator (hEmeas m), setLIntegral_const]
        _ < ⊤ := by
            refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
            have hsumm : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) :=
              dyadic_summable_bl hβpos
            have hle_sum : (∑' m : ℕ, ENNReal.ofReal ((m + 1 : ℝ) ^ 2) * volume (Eset m)) ≤
                ENNReal.ofReal (∑' m : ℕ, ((m + 1 : ℝ) ^ 2) * (C * (exp (-(m : ℝ))) ^ β)) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
              refine tsum_le_tsum (fun m => ?_)
              rw [← ENNReal.ofReal_toReal (measure_ne_top volume (Eset m)),
                ← ENNReal.ofReal_mul (sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hsub Q hQcard hQmax (exp (-(m : ℝ))) (exp_pos _)) (sq_nonneg _))
            exact hle_sum.trans_lt ENNReal.ofReal_lt_top
    have hlog_int : Integrable (fun t => log ‖torusEval P (dualMap (ψ k) t)‖) volume := by
      apply ((integrable_const (1 : ℝ)).add hlog2_int).mono'
        (((torusEval P).continuous.comp (dualMap_cont (ψ k))).norm.measurable.log).aestronglyMeasurable
      filter_upwards with t
      rw [Real.norm_eq_abs]
      change |log ‖torusEval P (dualMap (ψ k) t)‖| ≤ 1 + (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2
      nlinarith only [sq_nonneg (|log ‖torusEval P (dualMap (ψ k) t)‖| - 1),
        sq_abs (log ‖torusEval P (dualMap (ψ k) t)‖)]
    exact ⟨hbd, hlog_int, hlog2_int, hae_pos⟩
  have htor_tendsto : Tendsto (fun lam : ℝ => ∫ x : Torus s, truncLog lam ‖torusEval P x‖)
      atTop (𝓝 (logMeasure P)) := by
    have hlogP := log_integrable hP
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖log ‖torusEval P x‖‖)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      exact (((continuous_const.max (torusEval P).continuous.norm).log
        (fun x => (lt_of_lt_of_le (exp_pos _) (le_max_left _ _)).ne')).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      filter_upwards [hlogP.2] with x hx
      have hpos : 0 < ‖torusEval P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      simpa only [Real.norm_eq_abs] using abs_truncLog_le hlam hpos
    · exact hlogP.1.norm
    · filter_upwards [hlogP.2] with x hx
      have hpos : 0 < ‖torusEval P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (-log ‖torusEval P x‖)] with lam hlam
      unfold truncLog
      have hle : exp (-lam) ≤ ‖torusEval P x‖ := by
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [max_eq_right hle]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨lam, hlam_pos, hlam_M, hlam_tor⟩ :
      ∃ lam : ℝ, 0 < lam ∧ M / lam < ε / 3 ∧
        |(∫ x : Torus s, truncLog lam ‖torusEval P x‖) - logMeasure P| < ε / 3 := by
    have h1 : ∀ᶠ lam : ℝ in atTop, 0 < lam := eventually_gt_atTop 0
    have h2 : ∀ᶠ lam : ℝ in atTop, M / lam < ε / 3 := by
      filter_upwards [eventually_gt_atTop (max 1 (3 * M / ε))] with lam hlam
      have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam.le)
      rw [div_lt_iff₀ hlam0]
      have hgt : 3 * M / ε < lam := (le_max_right _ _).trans_lt hlam
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have h3 : ∀ᶠ lam : ℝ in atTop,
        |(∫ x : Torus s, truncLog lam ‖torusEval P x‖) - logMeasure P| < ε / 3 := by
      have := Metric.tendsto_nhds.mp htor_tendsto (ε / 3) (by positivity)
      simpa only [Real.dist_eq] using this
    obtain ⟨lam, ⟨h1', h2'⟩, h3'⟩ := ((h1.and h2).and h3).exists
    exact ⟨lam, h1', h2', h3'⟩
  let F : C(Torus s, ℝ) :=
    ⟨fun x => truncLog lam ‖torusEval P x‖,
      (continuous_const.max (torusEval P).continuous.norm).log
        (fun x => (lt_of_lt_of_le (exp_pos _) (le_max_left _ _)).ne')⟩
  have hweyl := Metric.tendsto_nhds.mp (weyl_equidist_real hav F) (ε / 3) (by positivity)
  filter_upwards [hweyl, hL2_ev] with k hk ⟨hbd, hlog_int, hlog2_int, hae_pos⟩
  have hF_int : Integrable (fun t : UnitAddCircle => F (dualMap (ψ k) t)) volume :=
    (F.continuous.comp (dualMap_cont (ψ k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_nn : 0 ≤ (∫ t : UnitAddCircle, F (dualMap (ψ k) t)) -
      ∫ t : UnitAddCircle, log ‖torusEval P (dualMap (ψ k) t)‖ := by
    rw [← integral_sub hF_int hlog_int]
    exact integral_nonneg_of_ae (hae_pos.mono fun t hpos => (truncLog_sub_bounds hlam_pos hpos).1)
  have hdiff_le : (∫ t : UnitAddCircle, F (dualMap (ψ k) t)) -
      ∫ t : UnitAddCircle, log ‖torusEval P (dualMap (ψ k) t)‖ ≤ M / lam := by
    rw [← integral_sub hF_int hlog_int]
    calc
      ∫ t, (F (dualMap (ψ k) t) - log ‖torusEval P (dualMap (ψ k) t)‖)
        ≤ ∫ t, (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2 / lam :=
          integral_mono_ae (hF_int.sub hlog_int) (hlog2_int.div_const lam)
            (hae_pos.mono fun t hpos => (truncLog_sub_bounds hlam_pos hpos).2)
      _ = (∫ t, (log ‖torusEval P (dualMap (ψ k) t)‖) ^ 2) / lam := integral_div lam _
      _ ≤ M / lam := div_le_div_of_nonneg_right hbd hlam_pos.le
  rw [Real.dist_eq] at hk ⊢
  have h1 : |(∫ t, log ‖torusEval P (dualMap (ψ k) t)‖) - ∫ t, F (dualMap (ψ k) t)| ≤ M / lam := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le
  have htri : (∫ t, log ‖torusEval P (dualMap (ψ k) t)‖) - logMeasure P =
      ((∫ t, log ‖torusEval P (dualMap (ψ k) t)‖) - ∫ t, F (dualMap (ψ k) t)) +
        ((∫ t, F (dualMap (ψ k) t)) - ∫ x, F x) + ((∫ x, F x) - logMeasure P) := by ring
  rw [htri]
  have h3 : |(∫ x, F x) - logMeasure P| < ε / 3 := hlam_tor
  calc
    _ ≤ |((∫ t, log ‖torusEval P (dualMap (ψ k) t)‖) - ∫ t, F (dualMap (ψ k) t)) +
          ((∫ t, F (dualMap (ψ k) t)) - ∫ x, F x)| + |(∫ x, F x) - logMeasure P| := abs_add_le _ _
    _ ≤ |(∫ t, log ‖torusEval P (dualMap (ψ k) t)‖) - ∫ t, F (dualMap (ψ k) t)| +
          |(∫ t, F (dualMap (ψ k) t)) - ∫ x, F x| + |(∫ x, F x) - logMeasure P| := by
      linarith [abs_add_le ((∫ t, log ‖torusEval P (dualMap (ψ k) t)‖) - ∫ t, F (dualMap (ψ k) t))
        ((∫ t, F (dualMap (ψ k) t)) - ∫ x, F x)]
    _ < ε := by linarith

/-- Evaluation of `Polynomial.toLaurent Q` on `UnitAddCircle` agrees with complex polynomial evaluation. -/
theorem eval1_toLaurent (Q : ℤ[X]) (t : UnitAddCircle) :
    eval1 (laurentToComplex (Polynomial.toLaurent Q)) t =
      (Q.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle t : ℂ) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hmap : laurentToComplex (Polynomial.toLaurent (p + q)) =
        laurentToComplex (Polynomial.toLaurent p) + laurentToComplex (Polynomial.toLaurent q) := by
      ext m
      simp [laurentToComplex, map_add]
    rw [hmap, Polynomial.map_add, Polynomial.eval_add, ← hp, ← hq]
    unfold eval1
    exact Finsupp.sum_add_index' (by simp) (by intros; ring)
  | monomial n a =>
    have htl : Polynomial.toLaurent (Polynomial.monomial n a) =
        AddMonoidAlgebra.single (n : ℤ) a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow, LaurentPolynomial.single_eq_C_mul_T]
    have hlc : laurentToComplex (AddMonoidAlgebra.single (n : ℤ) a) =
        Finsupp.single (n : ℤ) (a : ℂ) := by
      ext m
      change (((AddMonoidAlgebra.single (n : ℤ) a).coeff m : ℤ) : ℂ) = Finsupp.single (n : ℤ) (a : ℂ) m
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [htl, hlc]
    unfold eval1
    rw [Finsupp.sum_single_index (by simp)]
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    simp only [Int.coe_castRingHom, AddCircle.fourier_apply, ← Circle.coe_pow,
      ← AddCircle.toCircle_nsmul, natCast_zsmul]

/-- Relates `Real.log (FirstLimit.M Q)` to the `UnitAddCircle` integral of `log ‖eval1 ...‖`. -/
theorem log_M_eq_integral (Q : ℤ[X]) :
    Real.log (FirstLimit.M Q) =
      ∫ t : UnitAddCircle, log ‖eval1 (laurentToComplex (Polynomial.toLaurent Q)) t‖ := by
  simp_rw [eval1_toLaurent]
  unfold FirstLimit.M
  rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Polynomial.logMahlerMeasure_def,
    circleAverage_def, smul_eq_mul]
  let g (θ : ℝ) : ℝ := log ‖(Q.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖
  have hsub := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1)
    (c := 2 * π) (by positivity)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ = _
  rw [← hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcircle : ∀ x : ℝ, g (2 * π * x) =
      log ‖(Q.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle (x : UnitAddCircle) : ℂ)‖ := by
    intro x
    dsimp only [g]
    congr 3
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    congr 1; push_cast; ring
  simp_rw [hcircle]
  change ∫ x in Set.Ioc (0 : ℝ) 1,
      log ‖(Q.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle (x : UnitAddCircle) : ℂ)‖ =
    ∫ t : AddCircle (1 : ℝ),
      log ‖(Q.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle t : ℂ)‖ ∂AddCircle.haarAddCircle
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have h := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
    (fun t : UnitAddCircle => log ‖(Q.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle t : ℂ)‖)
  rwa [zero_add] at h

theorem eval1_mul_T_norm (Q : LaurentPolynomial ℤ) (n : ℤ) (t : UnitAddCircle) :
    ‖eval1 (laurentToComplex (Q * LaurentPolynomial.T n)) t‖ =
      ‖eval1 (laurentToComplex Q) t‖ := by
  have heq : eval1 (laurentToComplex (Q * LaurentPolynomial.T n)) t =
      eval1 (laurentToComplex Q) t * (AddCircle.fourier n t : ℂ) := by
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero =>
      have h0 : laurentToComplex (0 : LaurentPolynomial ℤ) = 0 := by ext m; simp [laurentToComplex]
      rw [zero_mul, h0]
      simp [eval1]
    | add p q hp hq =>
      have hadd : ∀ a b : LaurentPolynomial ℤ,
          laurentToComplex (a + b) = laurentToComplex a + laurentToComplex b := fun a b => by
        ext m; simp [laurentToComplex]
      have heval_add : ∀ u v : ℤ →₀ ℂ, eval1 (u + v) t = eval1 u t + eval1 v t := fun u v =>
        Finsupp.sum_add_index' (by simp) (by intros; ring)
      rw [add_mul, hadd, hadd, heval_add, heval_add, hp, hq]
      ring
    | single k c =>
      have hmul : AddMonoidAlgebra.single k c * LaurentPolynomial.T n =
          AddMonoidAlgebra.single (k + n) c := by
        rw [LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, mul_one]
      have hlc : ∀ (j : ℤ) (d : ℤ),
          laurentToComplex (AddMonoidAlgebra.single j d) = Finsupp.single j (d : ℂ) := fun j d => by
        ext m
        change (((AddMonoidAlgebra.single j d).coeff m : ℤ) : ℂ) = Finsupp.single j (d : ℂ) m
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> simp
      change eval1 (laurentToComplex (AddMonoidAlgebra.single k c * LaurentPolynomial.T n)) t =
        eval1 (laurentToComplex (AddMonoidAlgebra.single k c)) t * (AddCircle.fourier n t : ℂ)
      rw [hmul, hlc, hlc]
      unfold eval1
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have hadd_f : (AddCircle.fourier (k + n) t : ℂ) =
          (AddCircle.fourier k t : ℂ) * (AddCircle.fourier n t : ℂ) := by
        simp only [AddCircle.fourier_apply, add_smul, AddCircle.toCircle_add, Circle.coe_mul]
      rw [hadd_f]; ring
  rw [heq, norm_mul]
  have hn1 : ‖(AddCircle.fourier n t : ℂ)‖ = 1 := by simp [AddCircle.fourier_apply]
  rw [hn1, mul_one]

/-- Boyd–Lawton specialization for a sequence of 1D polynomials `Q k` matching `mapDomain (ψ k) P` up to a monomial shift. -/
theorem boyd_lawton_poly {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {ψ : ℕ → (Index s →+ ℤ)} (hav : ∀ v : Index s, v ≠ 0 → ∀ᶠ k in atTop, ψ k v ≠ 0)
    {Q : ℕ → ℤ[X]} {n : ℕ → ℤ}
    (hmatch : ∀ᶠ k in atTop,
      AddMonoidAlgebra.mapDomain (ψ k) P = Polynomial.toLaurent (Q k) * LaurentPolynomial.T (n k)) :
    Tendsto (fun k => FirstLimit.M (Q k)) atTop (𝓝 (Real.exp (logMeasure P))) := by
  have hPcoeff : P.coeff ≠ 0 := fun hz => hP (by ext v; simp [hz])
  have hlog : Tendsto (fun k => Real.log (FirstLimit.M (Q k))) atTop (𝓝 (logMeasure P)) := by
    refine (boyd_lawton hP hav).congr' ?_
    filter_upwards [hmatch] with k hk
    rw [log_M_eq_integral]
    congr 1; funext t
    rw [← eval1_spec1, spec1, hk, eval1_mul_T_norm]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  have hQne : ∀ᶠ k in atTop, Q k ≠ 0 := by
    have hPne : ∀ᶠ k in atTop, AddMonoidAlgebra.mapDomain (ψ k) P ≠ 0 := by
      have hpair : ∀ᶠ k in atTop, Set.InjOn (ψ k) (P.coeff.support : Set (Index s)) := by
        have hp : ∀ᶠ k in atTop, ∀ u ∈ (P.coeff.support : Set (Index s)),
            ∀ v ∈ (P.coeff.support : Set (Index s)), ψ k u = ψ k v → u = v := by
          rw [eventually_all_finite P.coeff.support.finite_toSet]
          intro u _
          rw [eventually_all_finite P.coeff.support.finite_toSet]
          intro v _
          by_cases huv : u = v
          · exact Eventually.of_forall fun _ _ => huv
          · filter_upwards [hav (u - v) (sub_ne_zero.mpr huv)] with k hk heq
            rw [map_sub, heq, sub_self] at hk
            exact (hk rfl).elim
        exact hp.mono fun _ hk _ hu _ hv => hk _ hu _ hv
      filter_upwards [hpair] with k hkinj hz
      have hsupp : (Finsupp.mapDomain (ψ k) P.coeff).support = P.coeff.support.image (ψ k) :=
        Finsupp.mapDomain_support_of_injOn P.coeff hkinj
      have hz' : Finsupp.mapDomain (ψ k) P.coeff = 0 := congrArg AddMonoidAlgebra.coeff hz
      rw [hz', Finsupp.support_zero] at hsupp
      have hemp : P.coeff.support = ∅ := Finset.image_eq_empty.mp hsupp.symm
      exact hPcoeff (Finsupp.support_eq_empty.mp hemp)
    filter_upwards [hmatch, hPne] with k hk hne hQ0
    rw [hQ0, map_zero, zero_mul] at hk
    exact hne hk
  filter_upwards [hQne] with k hk
  simp only [Function.comp_apply]
  have hMpos : 0 < FirstLimit.M (Q k) := by
    unfold FirstLimit.M
    have hne : (Q k).map (Int.castRingHom ℂ) ≠ 0 := by
      intro hz
      exact hk (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using hz))
    exact Polynomial.mahlerMeasure_pos_of_ne_zero hne
  exact Real.exp_log hMpos

end Manuscript.D26
