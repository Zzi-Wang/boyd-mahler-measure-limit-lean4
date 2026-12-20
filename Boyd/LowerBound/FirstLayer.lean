module

public import Boyd.LowerBound.MatchedDirections
public import Boyd.Sparse.Energy
public import Boyd.Specialization.BoydLawton

@[expose] public section

noncomputable section

open scoped BigOperators Polynomial ComplexConjugate Manuscript.D23
open Real Complex MeasureTheory Filter Topology UnitAddTorus Finset
open Manuscript.D23 Manuscript.D26

namespace FirstLimit

/-!
# Draft 27, Section 3: The First Unequal Layer (`le:three`, `eq:bin`, `eq:slack`)

Proves:
1. `integral_comp_charF_eq`: for any nonzero character `v : Index m`, `‖c‖ = 1`, and
   continuous `g : ℂ → ℝ`, `∫ y : Torus m, g (c * charF v y) = ∫ t : UnitAddCircle, g (AddCircle.toCircle t)`.
2. `varform_lower_bound`: 1D variational lower bound for `exp ∫ log (|A|^2 + τ |D|^2)`
   via `Manuscript.D23.stage` and `Manuscript.D23.parseval`.
3. `three_term_quad_bound`: 3-term quadratic minimization (`eq:threebd`).
4. `avg_log_one_add_tau` and `avg_three_term_gt`: exact averaging identity
   `(2/π) ∫_0^{π/2} (1/2) log(1 + a/(16 sin^2 θ)) = arsinh(√a / 4)` and the `> 0.325` lower bound.
5. `lemma_three`: Draft 27 Lemma `le:three` (1D and multivariate via Kronecker specializations
   and `weyl_equidist`).
6. `first_layer_binomial`: applies `lemma_three` to `(F, G, j)` from `good_matched_direction`
   to produce `D = (single v₁ s₁ + single v₂ s₂) * A` and the slack bound `m(A) + Δ < 0.013`.
-/

/-! ### 1. Character Pushforward Integration on `Torus m` -/

/-- For a nonzero integer `k` and continuous `f : UnitAddCircle → ℝ`,
`∫ t : UnitAddCircle, f (k • t) = ∫ t : UnitAddCircle, f t`. -/
lemma integral_unitAddCircle_zsmul {k : ℤ} (hk : k ≠ 0) {f : UnitAddCircle → ℝ}
    (hf : Continuous f) :
    (∫ t : UnitAddCircle, f (k • t)) = ∫ t : UnitAddCircle, f t := by
  have hpos : ∀ n : ℕ, 0 < n → (∫ t : UnitAddCircle, f ((n : ℤ) • t)) = ∫ t : UnitAddCircle, f t := by
    intro n hn
    change (∫ t : AddCircle (1 : ℝ), f ((n : ℤ) • t) ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ), f t ∂AddCircle.haarAddCircle
    rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle,
      ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)),
      ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ))]
    simp only [zero_add, smul_eq_mul, inv_one, one_mul]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcoe : ∀ x : ℝ, f ((n : ℤ) • (x : AddCircle (1 : ℝ))) = f (((n : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) := by
      intro x
      congr 1
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast]
    simp_rw [hcoe]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => f (u : AddCircle (1 : ℝ))) (a := (0 : ℝ)) (b := (1 : ℝ)) hnR
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [hcomp]
    have hper : Function.Periodic (fun u : ℝ => f (u : AddCircle (1 : ℝ))) 1 := fun u => by
      have hq : ((u + 1 : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) :=
        QuotientAddGroup.mk_add_of_mem u (AddSubgroup.mem_zmultiples 1)
      dsimp only
      rw [hq]
    have hcont_u : Continuous (fun u : ℝ => f (u : AddCircle (1 : ℝ))) :=
      hf.comp (continuous_quotient_mk')
    have hsum : ∀ m : ℕ, (∫ u in (0 : ℝ)..(m : ℝ), f (u : AddCircle (1 : ℝ))) =
        (m : ℝ) * ∫ u in (0 : ℝ)..(1 : ℝ), f (u : AddCircle (1 : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont_u.intervalIntegrable 0 m) (hcont_u.intervalIntegrable m (m + 1)),
          ih]
        have hshift := intervalIntegral.integral_comp_add_right
          (fun u : ℝ => f (u : AddCircle (1 : ℝ))) (m : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
        simp only [zero_add, add_comm (1 : ℝ) (m : ℝ)] at hshift
        rw [← hshift]
        have hper_m : ∀ u : ℝ, f (((u + (m : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
            f (u : AddCircle (1 : ℝ)) := fun u => by
          have := hper.nat_mul m u
          simpa [smul_eq_mul, mul_one] using this
        simp_rw [hper_m]
        ring
    rw [hsum n]
    field_simp [hnR]
  rcases Int.natAbs_eq k with hk_eq | hk_eq
  · have hpos_n : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    conv_lhs => rw [hk_eq]
    exact hpos k.natAbs hpos_n
  · have hpos_n : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    conv_lhs => rw [hk_eq]
    have hneg_fn : ∀ t : UnitAddCircle, f ((-(k.natAbs : ℤ)) • t) = f ((k.natAbs : ℤ) • (-t)) := fun t => by
      rw [neg_smul, smul_neg]
    simp_rw [hneg_fn]
    have hneg_eq := MeasureTheory.integral_neg_eq_self (fun t : UnitAddCircle => f ((k.natAbs : ℤ) • t))
      (volume : Measure UnitAddCircle)
    rw [hneg_eq]
    exact hpos k.natAbs hpos_n

/-- Integrating a continuous function composed with `c * charF v` (`v ≠ 0`, `‖c‖ = 1`) over `Torus m`
equals its integral over `UnitAddCircle`. -/
lemma integral_comp_charF_eq {m : ℕ} {v : Index m} (hv : v ≠ 0) {c : ℂ} (hc : ‖c‖ = 1)
    {g : ℂ → ℝ} (hg : Continuous g) :
    (∫ y : Torus m, g (c * Manuscript.D23.charF v y)) =
      ∫ t : UnitAddCircle, g (AddCircle.toCircle t : ℂ) := by
  have hex : ∃ i : Fin m, ofLex v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (ofLex.injective (funext hall))
  obtain ⟨i₀, hi₀⟩ := hex
  cases m with
  | zero => exact Fin.elim0 i₀
  | succ m' =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => UnitAddCircle) i₀
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => UnitAddCircle) i₀
    have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
    have hch : (∫ y : Torus (m' + 1), g (c * Manuscript.D23.charF v y)) =
        ∫ p : UnitAddCircle × (Fin m' → UnitAddCircle),
          g (c * Manuscript.D23.charF v (e.symm p)) := by
      have := hmp_symm.integral_comp' (g := fun y => g (c * Manuscript.D23.charF v y))
      simpa using this.symm
    rw [hch]
    have hint_prod : Integrable (fun p : UnitAddCircle × (Fin m' → UnitAddCircle) =>
        g (c * Manuscript.D23.charF v (e.symm p))) volume := by
      have hcont : Continuous (fun p : UnitAddCircle × (Fin m' → UnitAddCircle) =>
          g (c * Manuscript.D23.charF v (e.symm p))) := by
        refine hg.comp (continuous_const.mul ?_)
        have he_cont : Continuous e.symm :=
          continuous_pi fun j => by
            refine i₀.succAboveCases ?_ ?_ j
            · change Continuous (fun p : UnitAddCircle × (Fin m' → UnitAddCircle) => (e.symm p) i₀)
              simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_fst
            · intro k
              change Continuous (fun p : UnitAddCircle × (Fin m' → UnitAddCircle) => (e.symm p) (i₀.succAbove k))
              simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using
                (show Continuous (fun p : UnitAddCircle × (Fin m' → UnitAddCircle) => p.2 k) from
                  (continuous_apply k).comp continuous_snd)
        exact (Manuscript.D23.charF v).continuous.comp he_cont
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.volume_eq_prod] at hint_prod ⊢
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    have hinner : ∀ y' : Fin m' → UnitAddCircle,
        (∫ t : UnitAddCircle, g (c * Manuscript.D23.charF v (e.symm (t, y')))) =
          ∫ t : UnitAddCircle, g (AddCircle.toCircle t : ℂ) := by
      intro y'
      let w0 : ℂ := c * ∏ j : Fin m',
        (AddCircle.toCircle (ofLex v (i₀.succAbove j) • y' j) : ℂ)
      have hw0_norm : ‖w0‖ = 1 := by
        dsimp only [w0]
        rw [norm_mul, hc, one_mul, norm_prod]
        exact Finset.prod_eq_one fun j _ => Circle.norm_coe _
      have hsplit : ∀ t : UnitAddCircle,
          c * Manuscript.D23.charF v (e.symm (t, y')) =
            w0 * (AddCircle.toCircle (ofLex v i₀ • t) : ℂ) := fun t => by
        have hchar : Manuscript.D23.charF v (e.symm (t, y')) =
            ∏ j : Fin (m' + 1), (AddCircle.toCircle (ofLex v j • (e.symm (t, y')) j) : ℂ) := rfl
        rw [hchar, Fin.prod_univ_succAbove _ i₀]
        have h0 : (e.symm (t, y')) i₀ = t := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hrest : ∀ j : Fin m', (e.symm (t, y')) (i₀.succAbove j) = y' j := fun j => by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp_rw [h0, hrest]
        dsimp only [w0]; ring
      simp_rw [hsplit]
      have hcont_t : Continuous (fun t : UnitAddCircle => g (w0 * (AddCircle.toCircle t : ℂ))) :=
        hg.comp (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
      rw [integral_unitAddCircle_zsmul hi₀ hcont_t]
      -- Rotate by `α : UnitAddCircle` with `toCircle α = w0`.
      let α : UnitAddCircle := ((Complex.arg w0 / (2 * π) : ℝ) : UnitAddCircle)
      have hα : (AddCircle.toCircle α : ℂ) = w0 := by
        dsimp only [α]
        rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
        have harg : (↑(2 * π / 1 * (Complex.arg w0 / (2 * π))) : ℂ) * Complex.I =
            (Complex.arg w0 : ℂ) * Complex.I := by
          have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
          congr 1; exact_mod_cast (by field_simp [h2pi] : 2 * π / 1 * (Complex.arg w0 / (2 * π)) = Complex.arg w0)
        rw [harg]
        have hmul := Complex.norm_mul_exp_arg_mul_I w0
        rw [hw0_norm, Complex.ofReal_one, one_mul] at hmul
        exact hmul
      have hrot : ∀ t : UnitAddCircle,
          w0 * (AddCircle.toCircle t : ℂ) = (AddCircle.toCircle (α + t) : ℂ) := fun t => by
        rw [AddCircle.toCircle_add, Circle.coe_mul, hα]
      simp_rw [hrot]
      exact MeasureTheory.integral_add_left_eq_self
        (fun t : UnitAddCircle => g (AddCircle.toCircle t : ℂ)) α
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]

/-! ### 2. 1D Variational Inequality (`eq:varform`) -/

/-- The integer lattice element in `Index 1` corresponding to `k : ℤ`. -/
def idx1 (k : ℤ) : Manuscript.D23.Index 1 := toLex (fun _ : Fin 1 => k)

lemma idx1_le_zero_iff (k : ℤ) : idx1 k ≤ 0 ↔ k ≤ 0 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases lt_or_eq_of_le h with hlt' | heq
    · obtain ⟨i, _, hi⟩ := hlt'
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      change k < 0 at hi
      omega
    · have h0 : k = 0 := congrFun (congrArg ofLex heq) 0
      omega
  · intro hk
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact le_of_lt ⟨0, fun j hj => absurd hj (by omega), hlt⟩
    · exact le_of_eq (by apply ofLex.injective; ext i; rfl)

lemma idx1_eq_zero_iff (k : ℤ) : idx1 k = 0 ↔ k = 0 := by
  constructor
  · intro h; exact congrFun (congrArg ofLex h) 0
  · intro h; subst h; apply ofLex.injective; ext i; rfl

lemma idx1_sub (a b : ℤ) : idx1 (a - b) = idx1 a - idx1 b := by
  apply ofLex.injective; ext i; rfl

/-- Embed a 1D integer polynomial `P : ℤ[X]` into `Laurent (Index 1)`. -/
def polyToLaurent1 (P : ℤ[X]) : Manuscript.D23.Laurent (Manuscript.D23.Index 1) :=
  ∑ k ∈ P.support, AddMonoidAlgebra.single (idx1 (k : ℤ)) (P.coeff k)

lemma polyToLaurent1_coeff_nat (P : ℤ[X]) (k : ℕ) :
    (polyToLaurent1 P).coeff (idx1 (k : ℤ)) = P.coeff k := by
  unfold polyToLaurent1
  rw [laurent_coeff_finset_sum]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro b _ hbk
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      have h1 : (b : ℤ) = (k : ℤ) := (congrFun (congrArg ofLex heq) 0).symm
      exact hbk (by exact_mod_cast h1)
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.notMem_support_iff.mp hk).symm
    · intro b hb
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      have h1 : (b : ℤ) = (k : ℤ) := (congrFun (congrArg ofLex heq) 0).symm
      have hbk : b = k := by exact_mod_cast h1
      exact hk (hbk ▸ hb)

lemma torusEval_polyToLaurent1 (P : ℤ[X]) (x : Torus 1) :
    Manuscript.D23.torusEval (polyToLaurent1 P) x =
      (P.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle (x 0) : ℂ) := by
  unfold polyToLaurent1
  have hsum_eval : ∀ (S : Finset ℕ) (c : ℕ → ℤ),
      Manuscript.D23.torusEval (∑ k ∈ S, AddMonoidAlgebra.single (idx1 (k : ℤ)) (c k)) x =
        ∑ k ∈ S, (c k : ℂ) * (AddCircle.toCircle (x 0) : ℂ) ^ k := by
    intro S c
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change Manuscript.D23.torusEval (0 : Manuscript.D23.Laurent (Manuscript.D23.Index 1)) x = 0
      simp [Manuscript.D23.torusEval]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : Manuscript.D23.torusEval
          (AddMonoidAlgebra.single (idx1 (a : ℤ)) (c a) +
            ∑ k ∈ S, AddMonoidAlgebra.single (idx1 (k : ℤ)) (c k)) x =
          Manuscript.D23.torusEval (AddMonoidAlgebra.single (idx1 (a : ℤ)) (c a)) x +
            Manuscript.D23.torusEval (∑ k ∈ S, AddMonoidAlgebra.single (idx1 (k : ℤ)) (c k)) x := by
        rw [← Manuscript.D23.evalHom_apply, ← Manuscript.D23.evalHom_apply, ← Manuscript.D23.evalHom_apply, map_add]
      rw [hadd, ih, torusEval_single]
      congr 1
      have hch : Manuscript.D23.charF (idx1 (a : ℤ)) x = (AddCircle.toCircle (x 0) : ℂ) ^ a := by
        change (∏ i : Fin 1, (AddCircle.toCircle ((a : ℤ) • x i) : ℂ)) = _
        rw [Fin.prod_univ_one, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
      rw [hch]
  rw [hsum_eval, Polynomial.eval_eq_sum]
  rw [Polynomial.sum_def]
  have hsupp : (P.map (Int.castRingHom ℂ)).support = P.support := by
    ext k
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_map, eq_intCast]
    exact Int.cast_ne_zero
  rw [hsupp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coeff_map, eq_intCast]

lemma cf_torusEval_polyToLaurent1_mul (P : ℤ[X]) (F : Manuscript.D23.Trig 1) (n : ℕ)
    (hF_neg : ∀ k : ℤ, k < 0 → Manuscript.D23.cf F (idx1 k) = 0) :
    Manuscript.D23.cf (Manuscript.D23.torusEval (polyToLaurent1 P) * F) (idx1 (n : ℤ)) =
      cprod (polySeq (P.map (Int.castRingHom ℂ))) (fun k => Manuscript.D23.cf F (idx1 (k : ℤ))) n := by
  have htor : Manuscript.D23.torusEval (polyToLaurent1 P) =
      ∑ k ∈ P.support, (P.coeff k : ℂ) • Manuscript.D23.charF (idx1 (k : ℤ)) := by
    ext x
    rw [FunLike.coe_sum, Finset.sum_apply, torusEval_polyToLaurent1, Polynomial.eval_eq_sum,
      Polynomial.sum_def]
    have hsupp : (P.map (Int.castRingHom ℂ)).support = P.support := by
      ext k; simp [Polynomial.mem_support_iff]
    rw [hsupp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_map, eq_intCast]
    congr 1
    change (AddCircle.toCircle (x 0) : ℂ) ^ k =
      ∏ i : Fin 1, (AddCircle.toCircle ((k : ℤ) • x i) : ℂ)
    rw [Fin.prod_univ_one, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  rw [htor, Finset.sum_mul]
  have hcf_sum : ∀ (S : Finset ℕ) (g : ℕ → Manuscript.D23.Trig 1) (m : Manuscript.D23.Index 1),
      Manuscript.D23.cf (∑ k ∈ S, g k) m = ∑ k ∈ S, Manuscript.D23.cf (g k) m := by
    intro S g m
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [Manuscript.D23.cf_def]
      simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Manuscript.D23.cf_add, ih]
  rw [hcf_sum]
  have hterm : ∀ k ∈ P.support,
      Manuscript.D23.cf (((P.coeff k : ℂ) • Manuscript.D23.charF (idx1 (k : ℤ))) * F) (idx1 (n : ℤ)) =
        (P.coeff k : ℂ) * Manuscript.D23.cf F (idx1 ((n : ℤ) - (k : ℤ))) := fun k _ => by
    rw [smul_mul_assoc, Manuscript.D23.cf_const_mul, Manuscript.D23.cf_mul_char, idx1_sub]
  rw [Finset.sum_congr rfl hterm]
  unfold cprod
  have hsub : ∀ k ∈ P.support,
      (P.coeff k : ℂ) * Manuscript.D23.cf F (idx1 ((n : ℤ) - (k : ℤ))) =
        if k ∈ Finset.range (n + 1) then
          polySeq (P.map (Int.castRingHom ℂ)) k * Manuscript.D23.cf F (idx1 ((n - k : ℕ) : ℤ))
        else 0 := by
    intro k _
    split_ifs with hk
    · have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hle
      rw [hcast]
      simp [polySeq]
    · have hgt : n < k := by rw [Finset.mem_range] at hk; omega
      have hneg : (n : ℤ) - (k : ℤ) < 0 := by omega
      rw [hF_neg _ hneg, mul_zero]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  refine Finset.sum_subset (fun k hk => (Finset.mem_filter.mp hk).2) ?_
  intro k hk hnot
  rw [Finset.mem_filter, not_and] at hnot
  have hnot_supp : k ∉ P.support := fun hs => hnot hs hk
  simp [polySeq, Polynomial.notMem_support_iff.mp hnot_supp]

/-- Formal power series quotient `R = Q / P` in `ℤ[[X]]` when `P.coeff 0 = 1`. -/
def formalQuotZ (P Q : ℤ[X]) : ℕ → ℤ
  | n => Q.coeff n - ∑ k ∈ Finset.Ico 1 (n + 1),
      if _h : 1 ≤ k ∧ k ≤ n then P.coeff k * formalQuotZ P Q (n - k) else 0
termination_by n => n
decreasing_by omega

lemma formalQuotZ_spec {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P.coeff k * formalQuotZ P Q (n - k) = Q.coeff n := by
  have hdef : formalQuotZ P Q n =
      Q.coeff n - ∑ k ∈ Finset.Ico 1 (n + 1), P.coeff k * formalQuotZ P Q (n - k) := by
    conv_lhs => rw [formalQuotZ]
    refine congrArg (Q.coeff n - ·) (Finset.sum_congr rfl fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    exact dite_eq_left ⟨hk'.1, by omega⟩
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.sub_zero, hP0, one_mul, hdef]
  ring

lemma formalQuotZ_cprod {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) :
    cprod (polySeq (P.map (Int.castRingHom ℂ))) (fun n => (formalQuotZ P Q n : ℂ)) =
      polySeq (Q.map (Int.castRingHom ℂ)) := by
  funext n
  unfold cprod polySeq
  simp only [Polynomial.coeff_map, eq_intCast]
  have h := formalQuotZ_spec (Q := Q) hP0 n
  exact_mod_cast h

/-- Formal power series cancellation: if `a 0 ≠ 0` and `cprod a b = cprod a c`, then `b = c`. -/
lemma cprod_left_cancel {a b c : ℕ → ℂ} (ha0 : a 0 ≠ 0) (h : cprod a b = cprod a c) :
    b = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrFun h n
    unfold cprod at hn
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.sub_zero] at hn
    have hrest : ∑ k ∈ Finset.Ico 1 (n + 1), a k * b (n - k) =
        ∑ k ∈ Finset.Ico 1 (n + 1), a k * c (n - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkn := (Finset.mem_Ico.mp hk).2
      rw [ih (n - k) (by omega)]
    rw [hrest] at hn
    exact mul_left_cancel₀ ha0 (add_right_cancel hn)

/-- 1D Variational lower bound (`eq:varform`): if `P.coeff 0 = 1`, `R = formalQuotZ P Q`,
and for a fixed finite set `S : Finset ℕ`, `C ≤ ∑ k ∈ S, ‖q k‖^2 + τ * ∑ k ∈ S, ‖(cprod q R) k‖^2`
for all `q : ℕ → ℂ` with `q 0 = 1`, then
`C ≤ exp (∫ t : UnitAddCircle, log (‖P(e^{2πit})‖^2 + τ * ‖Q(e^{2πit})‖^2))`. -/
theorem varform_lower_bound {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) {τ C : ℝ} (hτ : 0 < τ)
    (S : Finset ℕ)
    (hquad : ∀ q : ℕ → ℂ, q 0 = 1 →
      C ≤ (∑ k ∈ S, ‖q k‖ ^ 2) + τ * (∑ k ∈ S, ‖cprod q (fun n => (formalQuotZ P Q n : ℂ)) k‖ ^ 2)) :
    C ≤ Real.exp (∫ x : Torus 1,
      Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
        τ * ‖Manuscript.D23.torusEval (polyToLaurent1 Q) x‖ ^ 2)) := by
  set P₁ := polyToLaurent1 P
  set Q₁ := polyToLaurent1 Q
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Manuscript.D23.Laurent (Manuscript.D23.Index 1) => R.coeff (idx1 ((0 : ℕ) : ℤ))) h0
    rw [polyToLaurent1_coeff_nat P 0, hP0] at hc
    exact one_ne_zero hc
  -- Step 1: for any `δ > 0`, `C ≤ exp (∫ x, log (max δ (|P₁(x)|^2 + τ |Q₁(x)|^2)))`.
  have hdelta_bd : ∀ δ : ℝ, 0 < δ →
      C ≤ Real.exp (∫ x : Torus 1,
        Real.log (max δ (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2))) := by
    intro δ hδ
    let u : Manuscript.D23.Trig 1 :=
      ⟨fun x => Complex.ofReal ((1 / 2 : ℝ) * Real.log (max δ (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
        τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2))), by
        refine Complex.continuous_ofReal.comp (continuous_const.mul (Continuous.log ?_ ?_))
        · exact continuous_const.max (((Manuscript.D23.torusEval P₁).continuous.norm.pow 2).add
            (continuous_const.mul ((Manuscript.D23.torusEval Q₁).continuous.norm.pow 2)))
        · intro x; exact (lt_of_lt_of_le hδ (le_max_left _ _)).ne'⟩
    have hr : ∀ x, conj (u x) = u x := fun x => Complex.conj_ofReal _
    have hstage_le : ∀ n : ℕ,
        C ≤ Real.exp (2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n) := by
      intro n
      set st := Manuscript.D23.stage u n
      have hst_neg : ∀ k : ℤ, k < 0 → Manuscript.D23.cf st (idx1 k) = 0 := fun k hk => by
        have hle : idx1 k ≤ 0 := (idx1_le_zero_iff k).mpr hk.le
        have hne : idx1 k ≠ 0 := fun h => hk.ne ((idx1_eq_zero_iff k).mp h)
        dsimp only [st]
        rw [Manuscript.D23.stage, Manuscript.D23.multiplier_coeff _ _ _ hle, ite_eq_right hne]
      have hst_0 : Manuscript.D23.cf st (idx1 0) = 1 := by
        have h0 : idx1 0 = 0 := (idx1_eq_zero_iff 0).mpr rfl
        dsimp only [st]
        rw [h0, Manuscript.D23.stage, Manuscript.D23.multiplier_coeff _ _ 0 le_rfl, ite_eq_left rfl]
      let h : ℕ → ℂ := fun k => Manuscript.D23.cf st (idx1 (k : ℤ))
      let q : ℕ → ℂ := fun k => Manuscript.D23.cf (Manuscript.D23.torusEval P₁ * st) (idx1 (k : ℤ))
      let r : ℕ → ℂ := fun k => Manuscript.D23.cf (Manuscript.D23.torusEval Q₁ * st) (idx1 (k : ℤ))
      have hq_eq : q = cprod (polySeq (P.map (Int.castRingHom ℂ))) h :=
        funext fun k => cf_torusEval_polyToLaurent1_mul P st k hst_neg
      have hr_eq : r = cprod (polySeq (Q.map (Int.castRingHom ℂ))) h :=
        funext fun k => cf_torusEval_polyToLaurent1_mul Q st k hst_neg
      have hq0 : q 0 = 1 := by
        rw [hq_eq]
        change ∑ k ∈ Finset.range 1, polySeq (P.map (Int.castRingHom ℂ)) k * h (0 - k) = 1
        simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, polySeq,
          Polynomial.coeff_map, eq_intCast, hP0, Int.cast_one, one_mul]
        exact hst_0
      have hr_cprod : r = cprod q (fun k => (formalQuotZ P Q k : ℂ)) := by
        have ha0 : polySeq (P.map (Int.castRingHom ℂ)) 0 ≠ 0 := by
          simp [polySeq, hP0]
        apply cprod_left_cancel ha0
        calc cprod (polySeq (P.map (Int.castRingHom ℂ))) r
            = cprod (polySeq (P.map (Int.castRingHom ℂ))) (cprod (polySeq (Q.map (Int.castRingHom ℂ))) h) := by
              rw [hr_eq]
          _ = cprod (cprod (polySeq (P.map (Int.castRingHom ℂ))) (polySeq (Q.map (Int.castRingHom ℂ)))) h :=
              (cprod_assoc _ _ _).symm
          _ = cprod (cprod (polySeq (Q.map (Int.castRingHom ℂ))) (polySeq (P.map (Int.castRingHom ℂ)))) h := by
              rw [cprod_comm (polySeq (P.map (Int.castRingHom ℂ)))]
          _ = cprod (polySeq (Q.map (Int.castRingHom ℂ))) q := by
              rw [cprod_assoc, ← hq_eq]
          _ = cprod (cprod (polySeq (P.map (Int.castRingHom ℂ))) (fun k => (formalQuotZ P Q k : ℂ))) q := by
              rw [formalQuotZ_cprod hP0]
          _ = cprod (polySeq (P.map (Int.castRingHom ℂ))) (cprod q (fun k => (formalQuotZ P Q k : ℂ))) := by
              rw [cprod_assoc, cprod_comm (fun k => (formalQuotZ P Q k : ℂ)) q]
      have hC_le := hquad q hq0
      rw [← hr_cprod] at hC_le
      -- Bound partial sums by Parseval integrals.
      have hP_pars := Manuscript.D23.parseval (Manuscript.D23.torusEval P₁ * st)
      have hQ_pars := Manuscript.D23.parseval (Manuscript.D23.torusEval Q₁ * st)
      have hinj : Function.Injective (fun k : ℕ => idx1 (k : ℤ)) := fun a b hab => by
        have h1 : (a : ℤ) = (b : ℤ) := congrFun (congrArg ofLex hab) 0
        exact_mod_cast h1
      have hq_sum_le : ∑ k ∈ S, ‖q k‖ ^ 2 ≤ ∫ x : Torus 1, ‖(Manuscript.D23.torusEval P₁ * st) x‖ ^ 2 := by
        have h1 : ∑ k ∈ S, ‖q k‖ ^ 2 =
            ∑ m ∈ S.image (fun k : ℕ => idx1 (k : ℤ)), ‖Manuscript.D23.cf (Manuscript.D23.torusEval P₁ * st) m‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        rw [h1]
        exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) hP_pars
      have hr_sum_le : ∑ k ∈ S, ‖r k‖ ^ 2 ≤ ∫ x : Torus 1, ‖(Manuscript.D23.torusEval Q₁ * st) x‖ ^ 2 := by
        have h1 : ∑ k ∈ S, ‖r k‖ ^ 2 =
            ∑ m ∈ S.image (fun k : ℕ => idx1 (k : ℤ)), ‖Manuscript.D23.cf (Manuscript.D23.torusEval Q₁ * st) m‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        rw [h1]
        exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) hQ_pars
      have hintP : Integrable (fun x : Torus 1 => ‖(Manuscript.D23.torusEval P₁ * st) x‖ ^ 2) volume :=
        ((Manuscript.D23.torusEval P₁ * st).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintQ : Integrable (fun x : Torus 1 => τ * ‖(Manuscript.D23.torusEval Q₁ * st) x‖ ^ 2) volume :=
        (continuous_const.mul ((Manuscript.D23.torusEval Q₁ * st).continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt_le : ∀ x : Torus 1,
          ‖(Manuscript.D23.torusEval P₁ * st) x‖ ^ 2 + τ * ‖(Manuscript.D23.torusEval Q₁ * st) x‖ ^ 2 ≤
            Real.exp (2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n) := by
        intro x
        have hmul_eq : ‖(Manuscript.D23.torusEval P₁ * st) x‖ ^ 2 + τ * ‖(Manuscript.D23.torusEval Q₁ * st) x‖ ^ 2 =
            (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2) * ‖st x‖ ^ 2 := by
          simp only [mul_apply, norm_mul, mul_pow]; ring
        rw [hmul_eq]
        have h1 : ‖Manuscript.D23.torusEval P₁ x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2 ≤
            Real.exp (2 * (u x).re) := by
          have hux : 2 * (u x).re = Real.log (max δ (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2)) := by
            simp only [u, ContinuousMap.coe_mk, Complex.ofReal_re]; ring
          rw [hux, Real.exp_log (lt_of_lt_of_le hδ (le_max_left _ _))]
          exact le_max_right _ _
        have h2 : ‖st x‖ ^ 2 = Real.exp (2 * (Manuscript.D23.cf u 0).re -
            2 * (Manuscript.D23.meanOp (Manuscript.D23.cube 1 n) u x).re) := by
          dsimp only [st]
          rw [Manuscript.D23.stage, Manuscript.D23.multiplier_norm (Manuscript.D23.cube_pos 1 n) hr,
            ← Real.exp_natCast_mul]
          congr 1; push_cast; ring
        calc (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2) * ‖st x‖ ^ 2
            ≤ Real.exp (2 * (u x).re) *
                Real.exp (2 * (Manuscript.D23.cf u 0).re -
                  2 * (Manuscript.D23.meanOp (Manuscript.D23.cube 1 n) u x).re) := by
              rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (2 * (Manuscript.D23.cf u 0).re +
                2 * ((u x).re - (Manuscript.D23.meanOp (Manuscript.D23.cube 1 n) u x).re)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n) := by
              apply Real.exp_le_exp.mpr
              have herr : (u x).re - (Manuscript.D23.meanOp (Manuscript.D23.cube 1 n) u x).re ≤
                  Manuscript.D23.stageError u n := by
                have h := (Complex.re_le_norm _).trans
                  ((u - Manuscript.D23.meanOp (Manuscript.D23.cube 1 n) u).norm_coe_le_norm x)
                simpa [Manuscript.D23.stageError] using h
              linarith
      calc C ≤ (∑ k ∈ S, ‖q k‖ ^ 2) + τ * (∑ k ∈ S, ‖r k‖ ^ 2) := hC_le
        _ ≤ (∫ x : Torus 1, ‖(Manuscript.D23.torusEval P₁ * st) x‖ ^ 2) +
              τ * (∫ x : Torus 1, ‖(Manuscript.D23.torusEval Q₁ * st) x‖ ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hr_sum_le hτ.le]
        _ = ∫ x : Torus 1, (‖(Manuscript.D23.torusEval P₁ * st) x‖ ^ 2 +
              τ * ‖(Manuscript.D23.torusEval Q₁ * st) x‖ ^ 2) := by
            rw [← integral_const_mul, ← integral_add hintP hintQ]
        _ ≤ ∫ _x : Torus 1, Real.exp (2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n) :=
            integral_mono (hintP.add hintQ) (integrable_const _) hpt_le
        _ = Real.exp (2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n) := by
            rw [integral_const, probReal_univ, one_smul]
    -- Send `n → ∞`: `stageError u n → 0`.
    have herr_lim : Tendsto (fun n => Manuscript.D23.stageError u n) atTop (𝓝 0) := by
      simpa only [Manuscript.D23.stageError, sub_self, norm_zero] using
        ((Manuscript.D23.fejer_tendsto u).const_sub u).norm
    have hexp_lim : Tendsto (fun n => Real.exp (2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n))
        atTop (𝓝 (Real.exp (2 * (Manuscript.D23.cf u 0).re))) := by
      have h1 : Tendsto (fun n => 2 * (Manuscript.D23.cf u 0).re + 2 * Manuscript.D23.stageError u n)
          atTop (𝓝 (2 * (Manuscript.D23.cf u 0).re)) := by
        simpa using (herr_lim.const_mul 2).const_add (2 * (Manuscript.D23.cf u 0).re)
      exact Real.continuous_exp.continuousAt.tendsto.comp h1
    have hC_lim : C ≤ Real.exp (2 * (Manuscript.D23.cf u 0).re) :=
      ge_of_tendsto hexp_lim (Eventually.of_forall hstage_le)
    have hcf0 : 2 * (Manuscript.D23.cf u 0).re =
        ∫ x : Torus 1, Real.log (max δ (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2)) := by
      rw [Manuscript.D23.cf_zero]
      have hre := Complex.reCLM.integral_comp_comm (Manuscript.D23.integrable_trig u)
      have hre' : (∫ x : Torus 1, u x).re = ∫ x : Torus 1, (u x).re := by
        simpa [Complex.reCLM_apply] using hre.symm
      rw [hre', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [u, ContinuousMap.coe_mk, Complex.ofReal_re]; ring
    rwa [hcf0] at hC_lim
  -- Step 2: send `δ_k = 1 / (k + 1) → 0⁺` via DCT.
  have hP₁_int : Integrable (fun x : Torus 1 => Real.log ‖Manuscript.D23.torusEval P₁ x‖) volume :=
    (Manuscript.D23.log_integrable hP₁_ne).1
  have hP₁_ae : ∀ᵐ x : Torus 1, ‖Manuscript.D23.torusEval P₁ x‖ ≠ 0 :=
    (Manuscript.D23.log_integrable hP₁_ne).2
  let M_sup : ℝ := ‖Manuscript.D23.torusEval P₁‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁‖ ^ 2 + 1
  have hM_sup_ge1 : 1 ≤ M_sup := by
    dsimp only [M_sup]; linarith [sq_nonneg ‖Manuscript.D23.torusEval P₁‖, mul_nonneg hτ.le (sq_nonneg ‖Manuscript.D23.torusEval Q₁‖)]
  let bound : Torus 1 → ℝ := fun x =>
    max (Real.log M_sup) (-(2 * Real.log ‖Manuscript.D23.torusEval P₁ x‖))
  have hbound_int : Integrable bound volume :=
    (integrable_const _).sup (hP₁_int.const_mul 2).neg
  let fn : ℕ → Torus 1 → ℝ := fun k x =>
    Real.log (max (1 / ((k : ℝ) + 1)) (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
      τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2))
  let flim : Torus 1 → ℝ := fun x =>
    Real.log (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2)
  have hmeas : ∀ k, AEStronglyMeasurable (fn k) volume := fun k => by
    have hcont : Continuous (fn k) := by
      refine Continuous.log ?_ ?_
      · exact continuous_const.max (((Manuscript.D23.torusEval P₁).continuous.norm.pow 2).add
          (continuous_const.mul ((Manuscript.D23.torusEval Q₁).continuous.norm.pow 2)))
      · intro x; exact (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (le_max_left _ _)).ne'
    exact hcont.aestronglyMeasurable
  have hdom : ∀ k, ∀ᵐ x : Torus 1, ‖fn k x‖ ≤ bound x := fun k => by
    filter_upwards [hP₁_ae] with x hx
    have hposP : 0 < ‖Manuscript.D23.torusEval P₁ x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    have hval_ge : ‖Manuscript.D23.torusEval P₁ x‖ ^ 2 ≤
        max (1 / ((k : ℝ) + 1)) (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2) := by
      have h1 : ‖Manuscript.D23.torusEval P₁ x‖ ^ 2 ≤
          ‖Manuscript.D23.torusEval P₁ x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2 := by
        have : 0 ≤ τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2 := by positivity
        linarith
      exact h1.trans (le_max_right _ _)
    have hval_le : max (1 / ((k : ℝ) + 1)) (‖Manuscript.D23.torusEval P₁ x‖ ^ 2 +
        τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2) ≤ M_sup := by
      refine max_le ?_ ?_
      · have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact h1.trans hM_sup_ge1
      · have h1 := (Manuscript.D23.torusEval P₁).norm_coe_le_norm x
        have h2 := (Manuscript.D23.torusEval Q₁).norm_coe_le_norm x
        have h1' : ‖Manuscript.D23.torusEval P₁ x‖ ^ 2 ≤ ‖Manuscript.D23.torusEval P₁‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2' : ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2 ≤ ‖Manuscript.D23.torusEval Q₁‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        dsimp only [M_sup]
        nlinarith [hτ]
    have hlo : 2 * Real.log ‖Manuscript.D23.torusEval P₁ x‖ ≤ fn k x := by
      have h1 := Real.log_le_log (sq_pos_of_pos hposP) hval_ge
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hhi : fn k x ≤ Real.log M_sup :=
      Real.log_le_log (lt_of_lt_of_le (sq_pos_of_pos hposP) hval_ge) hval_le
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_right (Real.log M_sup) (-(2 * Real.log ‖Manuscript.D23.torusEval P₁ x‖))],
      hhi.trans (le_max_left _ _)⟩
  have htend_ae : ∀ᵐ x : Torus 1, Tendsto (fun k => fn k x) atTop (𝓝 (flim x)) := by
    filter_upwards [hP₁_ae] with x hx
    have hpos : 0 < ‖Manuscript.D23.torusEval P₁ x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval Q₁ x‖ ^ 2 := by
      have hposP : 0 < ‖Manuscript.D23.torusEval P₁ x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
      positivity
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hpos
    filter_upwards [eventually_ge_atTop K] with k hk
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    dsimp only [fn, flim]
    rw [max_eq_right (hle.trans hK.le)]
  have hint_lim := tendsto_integral_of_dominated_convergence bound hmeas hbound_int hdom htend_ae
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hint_lim
  exact ge_of_tendsto hexp_lim (Eventually.of_forall fun k => hdelta_bd _ (by positivity))

/-! ### 3. Three-Term Quadratic Minimization (`eq:threebd`) -/

/-- Completion of the square in 1 complex variable:
`‖z‖^2 + τ * ‖z + w‖^2 ≥ (τ / (1 + τ)) * ‖w‖^2`. -/
private lemma quad_min_1 {z w : ℂ} {τ : ℝ} (hτ : 0 < τ) :
    (τ / (1 + τ)) * ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 + τ * ‖z + w‖ ^ 2 := by
  have h1 : 0 < 1 + τ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  have hid : (‖z‖ ^ 2 + τ * ‖z + w‖ ^ 2) * (1 + τ) - τ * ‖w‖ ^ 2 =
      ‖((1 + τ : ℝ) : ℂ) * z + (τ : ℂ) * w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  linarith [sq_nonneg ‖((1 + τ : ℝ) : ℂ) * z + (τ : ℂ) * w‖]

/-- 2-variable quadratic lower bound when `‖c‖ = 1`:
`‖z₁‖^2 + ‖z₂‖^2 + τ * ‖z₁ + c * z₂ + e‖^2 ≥ (τ / (1 + 2τ)) * ‖e‖^2`. -/
private lemma quad_min_2 {z₁ z₂ c e : ℂ} (hc : ‖c‖ = 1) {τ : ℝ} (hτ : 0 < τ) :
    (τ / (1 + 2 * τ)) * ‖e‖ ^ 2 ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + τ * ‖z₁ + c * z₂ + e‖ ^ 2 := by
  have hpar : (1 / 2 : ℝ) * ‖z₁ + c * z₂‖ ^ 2 ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
    have hcz : ‖c * z₂‖ ^ 2 = ‖z₂‖ ^ 2 := by rw [norm_mul, hc, one_mul]
    have hid : 2 * (‖z₁‖ ^ 2 + ‖c * z₂‖ ^ 2) = ‖z₁ + c * z₂‖ ^ 2 + ‖z₁ - c * z₂‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    linarith [sq_nonneg ‖z₁ - c * z₂‖]
  have hq := quad_min_1 (z := z₁ + c * z₂) (w := e) (τ := 2 * τ) (by linarith)
  have hcomb : (τ / (1 + 2 * τ)) * ‖e‖ ^ 2 = (1 / 2) * ((2 * τ / (1 + 2 * τ)) * ‖e‖ ^ 2) := by ring
  linarith

/-- Quadratic lower bound for `b = 2a` with `c ∈ {1, -1}` and nonzero integer `e`. -/
private lemma quad_min_double {q₁ q₂ : ℂ} {c e : ℤ} (hc : |c| = 1) (he : e ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    (2 * τ + τ ^ 2) / (1 + 3 * τ + τ ^ 2) ≤
      ‖q₁‖ ^ 2 + τ * ‖q₁ + (c : ℂ)‖ ^ 2 +
        ‖q₂‖ ^ 2 + τ * ‖q₂ + (c : ℂ) * q₁ + (e : ℂ)‖ ^ 2 := by
  have hq2 := quad_min_1 (z := q₂) (w := (c : ℂ) * q₁ + (e : ℂ)) hτ
  have hc_norm : ‖(c : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast hc
  have hc_sq : (c : ℂ) * (c : ℂ) = 1 := by
    have : c * c = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc with rfl | rfl <;> norm_num
    exact_mod_cast this
  set u : ℂ := (c : ℂ) * q₁
  have hu1 : ‖q₁‖ = ‖u‖ := by dsimp only [u]; rw [norm_mul, hc_norm, one_mul]
  have hu2 : ‖q₁ + (c : ℂ)‖ = ‖u + 1‖ := by
    have : u + 1 = (c : ℂ) * (q₁ + (c : ℂ)) := by dsimp only [u]; rw [mul_add, hc_sq]
    rw [this, norm_mul, hc_norm, one_mul]
  have hreal : u.re ^ 2 + τ * (u.re + 1) ^ 2 + (τ / (1 + τ)) * (u.re + (e : ℝ)) ^ 2 ≤
      ‖u‖ ^ 2 + τ * ‖u + 1‖ ^ 2 + (τ / (1 + τ)) * ‖u + (e : ℂ)‖ ^ 2 := by
    have h1 : u.re ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg u.im]
    have h2 : (u.re + 1) ^ 2 ≤ ‖u + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, add_zero]; nlinarith [sq_nonneg u.im]
    have h3 : (u.re + (e : ℝ)) ^ 2 ≤ ‖u + (e : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.intCast_re,
        Complex.add_im, Complex.intCast_im, add_zero]; nlinarith [sq_nonneg u.im]
    have htau_pos : 0 ≤ τ / (1 + τ) := by positivity
    nlinarith
  have h1d : (2 * τ + τ ^ 2) / (1 + 3 * τ + τ ^ 2) ≤
      u.re ^ 2 + τ * (u.re + 1) ^ 2 + (τ / (1 + τ)) * (u.re + (e : ℝ)) ^ 2 := by
    have hd1 : 0 < 1 + τ := by linarith
    have hd2 : 0 < 1 + 3 * τ + τ ^ 2 := by nlinarith
    have he_sq : (1 : ℝ) ≤ (e : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ e ^ 2 := by
        have h1 : 1 ≤ |e| := Int.one_le_abs he
        nlinarith [sq_abs e]
      exact_mod_cast this
    rw [div_le_iff₀ hd2]
    have hmul : (u.re ^ 2 + τ * (u.re + 1) ^ 2 + (τ / (1 + τ)) * (u.re + (e : ℝ)) ^ 2) *
          (1 + 3 * τ + τ ^ 2) - (2 * τ + τ ^ 2) =
        (((1 + 3 * τ + τ ^ 2) * u.re + τ * (1 + τ + (e : ℝ))) ^ 2 +
          τ * (1 + τ) * (((e : ℝ) ^ 2 - 1) + τ * ((e : ℝ) - 1) ^ 2)) / (1 + τ) := by
      field_simp [hd1.ne']
      ring
    have hnn : 0 ≤ (((1 + 3 * τ + τ ^ 2) * u.re + τ * (1 + τ + (e : ℝ))) ^ 2 +
        τ * (1 + τ) * (((e : ℝ) ^ 2 - 1) + τ * ((e : ℝ) - 1) ^ 2)) / (1 + τ) := by
      apply div_nonneg _ hd1.le
      refine add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ?_)
      exact add_nonneg (by linarith) (mul_nonneg hτ.le (sq_nonneg _))
    linarith
  have hstep : ‖q₁‖ ^ 2 + τ * ‖q₁ + (c : ℂ)‖ ^ 2 + (τ / (1 + τ)) * ‖u + (e : ℂ)‖ ^ 2 ≤
      ‖q₁‖ ^ 2 + τ * ‖q₁ + (c : ℂ)‖ ^ 2 + ‖q₂‖ ^ 2 + τ * ‖q₂ + (c : ℂ) * q₁ + (e : ℂ)‖ ^ 2 := by
    have hadd : q₂ + (c : ℂ) * q₁ + (e : ℂ) = q₂ + ((c : ℂ) * q₁ + (e : ℂ)) := by ring
    rw [hadd]
    dsimp only [u]
    linarith
  rw [hu1, hu2] at hstep ⊢
  linarith

/-- Three-term quadratic minimization (`eq:threebd`):
if `R : ℕ → ℤ` satisfies `1 ≤ R 0`, has a nonzero higher term, and is NOT a signed binomial
`1 ± z^a`, then there exists a finite set `S : Finset ℕ` such that for all `τ > 0` and `q : ℕ → ℂ`
with `q 0 = 1`, the weighted quadratic form is at least `(1 + 6τ + 5τ^2 + τ^3) / (1 + 3τ + τ^2)`. -/
theorem three_term_quad_bound {R : ℕ → ℤ} (hR0 : 1 ≤ R 0)
    (hnot_mon : ∃ k ≥ 1, R k ≠ 0)
    (hnot_bin : ¬ (R 0 = 1 ∧ ∃ a ≥ 1, |R a| = 1 ∧ ∀ k, k ≠ 0 → k ≠ a → R k = 0)) :
    ∃ S : Finset ℕ, ∀ (τ : ℝ), 0 < τ → ∀ (q : ℕ → ℂ), q 0 = 1 →
      (1 + 6 * τ + 5 * τ ^ 2 + τ ^ 3) / (1 + 3 * τ + τ ^ 2) ≤
        (∑ k ∈ S, ‖q k‖ ^ 2) + τ * (∑ k ∈ S, ‖cprod q (fun n => (R n : ℂ)) k‖ ^ 2) := by
  have hfrac_eq : ∀ τ : ℝ, 0 < τ →
      (1 + 6 * τ + 5 * τ ^ 2 + τ ^ 3) / (1 + 3 * τ + τ ^ 2) =
        1 + τ + (2 * τ + τ ^ 2) / (1 + 3 * τ + τ ^ 2) := fun τ hτ => by
    have hd : (1 + 3 * τ + τ ^ 2 : ℝ) ≠ 0 := by nlinarith
    field_simp [hd]; ring
  have hcprod0 : ∀ q : ℕ → ℂ, q 0 = 1 →
      cprod q (fun n => (R n : ℂ)) 0 = (R 0 : ℂ) := fun q hq0 => by
    simp [cprod, hq0]
  by_cases hR0_ge2 : 2 ≤ R 0
  · refine ⟨{0}, fun τ hτ q hq0 => ?_⟩
    rw [Finset.sum_singleton, Finset.sum_singleton, hq0, norm_one, one_pow, hcprod0 q hq0]
    have hR0_sq : (4 : ℝ) ≤ ‖(R 0 : ℂ)‖ ^ 2 := by
      rw [Complex.norm_intCast]
      have : (2 : ℝ) ≤ |(R 0 : ℝ)| := by
        rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ R 0))]
        exact_mod_cast hR0_ge2
      nlinarith
    have hd : 0 < 1 + 3 * τ + τ ^ 2 := by nlinarith
    rw [div_le_iff₀ hd]
    have h4 : 1 + 4 * τ ≤ 1 + τ * ‖(R 0 : ℂ)‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg τ, hτ, hd]
  · have hR0_eq : R 0 = 1 := by omega
    let a := Nat.find hnot_mon
    have ha_spec : a ≥ 1 ∧ R a ≠ 0 := Nat.find_spec hnot_mon
    have ha_min : ∀ k, 1 ≤ k → k < a → R k = 0 := fun k hk1 hka => by
      by_contra hne
      exact Nat.find_min hnot_mon hka ⟨hk1, hne⟩
    have hcprod_a : ∀ q : ℕ → ℂ, q 0 = 1 →
        cprod q (fun n => (R n : ℂ)) a = q a + (R a : ℂ) := fun q hq0 => by
      unfold cprod
      have hsplit : ∑ k ∈ Finset.range (a + 1), q k * (R (a - k) : ℂ) =
          q 0 * (R (a - 0) : ℂ) + q a * (R (a - a) : ℂ) := by
        have h0a : (0 : ℕ) ≠ a := by omega
        have hmem0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
        have hmema : a ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
        have hsub : ({0, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair h0a]
        · intro k hk hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hlt : a - k < a := by rw [Finset.mem_range] at hk; omega
          have hge : 1 ≤ a - k := by rw [Finset.mem_range] at hk; omega
          rw [ha_min (a - k) hge hlt, Int.cast_zero, mul_zero]
      rw [hsplit, hq0, Nat.sub_zero, Nat.sub_self, hR0_eq, Int.cast_one, one_mul, mul_one, add_comm]
    by_cases hRa_ge2 : 2 ≤ |R a|
    · refine ⟨{0, a}, fun τ hτ q hq0 => ?_⟩
      have h0a : (0 : ℕ) ≠ a := by omega
      rw [Finset.sum_pair h0a, Finset.sum_pair h0a, hq0, norm_one, one_pow, hcprod0 q hq0,
        hR0_eq, Int.cast_one, norm_one, one_pow, hcprod_a q hq0]
      have hq := quad_min_1 (z := q a) (w := (R a : ℂ)) hτ
      have hRa_sq : (4 : ℝ) ≤ ‖(R a : ℂ)‖ ^ 2 := by
        rw [Complex.norm_intCast]
        have : (2 : ℝ) ≤ |(R a : ℝ)| := by exact_mod_cast hRa_ge2
        nlinarith
      have hcmp : (2 * τ + τ ^ 2) / (1 + 3 * τ + τ ^ 2) ≤ (τ / (1 + τ)) * 4 := by
        have hd1 : 0 < 1 + τ := by linarith
        have hd2 : 0 < 1 + 3 * τ + τ ^ 2 := by nlinarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hd2 hd1]
        nlinarith [sq_nonneg τ]
      rw [hfrac_eq τ hτ]
      have hmul : (τ / (1 + τ)) * 4 ≤ (τ / (1 + τ)) * ‖(R a : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hRa_sq (by positivity)
      linarith
    · have hRa_abs : |R a| = 1 := by
        have h1 : 1 ≤ |R a| := Int.one_le_abs ha_spec.2
        omega
      have hex_b : ∃ k, a < k ∧ R k ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hnot_bin
        refine ⟨hR0_eq, a, ha_spec.1, hRa_abs, fun k hk0 hka => ?_⟩
        by_cases hlt : k < a
        · exact ha_min k (by omega) hlt
        · exact hno k (by omega)
      let b := Nat.find hex_b
      have hb_spec : a < b ∧ R b ≠ 0 := Nat.find_spec hex_b
      have hb_min : ∀ k, a < k → k < b → R k = 0 := fun k hka hkb => by
        by_contra hne
        exact Nat.find_min hex_b hkb ⟨hka, hne⟩
      have hcprod_b : ∀ q : ℕ → ℂ, q 0 = 1 →
          cprod q (fun n => (R n : ℂ)) b = q b + (R a : ℂ) * q (b - a) + (R b : ℂ) := fun q hq0 => by
        unfold cprod
        have hsub : ({0, b - a, b} : Finset ℕ) ⊆ Finset.range (b + 1) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [Finset.mem_range]; rcases hk with rfl | rfl | rfl <;> omega
        rw [← Finset.sum_subset hsub]
        · have h0_ne : (0 : ℕ) ∉ ({b - a, b} : Finset ℕ) := by simp; omega
          have hba_ne : b - a ≠ b := by omega
          rw [Finset.sum_insert h0_ne, Finset.sum_pair hba_ne, hq0, one_mul, Nat.sub_zero,
            Nat.sub_self, show b - (b - a) = a by omega]
          dsimp only
          rw [hR0_eq, Int.cast_one, mul_one]
          ring
        · intro k hk hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hk_lt : k < b + 1 := Finset.mem_range.mp hk
          have hbk_ne0 : b - k ≠ 0 := by omega
          have hbk_nea : b - k ≠ a := by omega
          have hbk_ltb : b - k < b := by omega
          dsimp only
          by_cases hlt : b - k < a
          · rw [ha_min (b - k) (by omega) hlt, Int.cast_zero, mul_zero]
          · rw [hb_min (b - k) (by omega) hbk_ltb, Int.cast_zero, mul_zero]
      by_cases hb2a : b = 2 * a
      · refine ⟨{0, a, b}, fun τ hτ q hq0 => ?_⟩
        have h0_not : (0 : ℕ) ∉ ({a, b} : Finset ℕ) := by simp; omega
        have hab : a ≠ b := by omega
        rw [Finset.sum_insert h0_not, Finset.sum_pair hab,
          Finset.sum_insert h0_not, Finset.sum_pair hab,
          hq0, norm_one, one_pow, hcprod0 q hq0, hR0_eq, Int.cast_one, norm_one, one_pow,
          hcprod_a q hq0, hcprod_b q hq0, show b - a = a by omega]
        have hqd := quad_min_double (q₁ := q a) (q₂ := q b) hRa_abs hb_spec.2 hτ
        rw [hfrac_eq τ hτ]
        linarith
      · refine ⟨{0, a, b - a, b}, fun τ hτ q hq0 => ?_⟩
        have h0_not : (0 : ℕ) ∉ ({a, b - a, b} : Finset ℕ) := by simp; omega
        have ha_not : a ∉ ({b - a, b} : Finset ℕ) := by simp; omega
        have hba_ne : b - a ≠ b := by omega
        rw [Finset.sum_insert h0_not, Finset.sum_insert ha_not, Finset.sum_pair hba_ne,
          Finset.sum_insert h0_not, Finset.sum_insert ha_not, Finset.sum_pair hba_ne,
          hq0, norm_one, one_pow, hcprod0 q hq0, hR0_eq, Int.cast_one, norm_one, one_pow,
          hcprod_a q hq0, hcprod_b q hq0]
        have hq1 := quad_min_1 (z := q a) (w := (R a : ℂ)) hτ
        have hRa_norm : ‖(R a : ℂ)‖ = 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast hRa_abs
        rw [hRa_norm, one_pow, mul_one] at hq1
        have hq2 := quad_min_2 (z₁ := q b) (z₂ := q (b - a)) (c := (R a : ℂ)) (e := (R b : ℂ)) hRa_norm hτ
        have hRb_sq : (1 : ℝ) ≤ ‖(R b : ℂ)‖ ^ 2 := by
          rw [Complex.norm_intCast]
          have : (1 : ℝ) ≤ |(R b : ℝ)| := by exact_mod_cast Int.one_le_abs hb_spec.2
          nlinarith
        have hq2' : τ / (1 + 2 * τ) ≤ ‖q b‖ ^ 2 + ‖q (b - a)‖ ^ 2 +
            τ * ‖q b + (R a : ℂ) * q (b - a) + (R b : ℂ)‖ ^ 2 := by
          have : τ / (1 + 2 * τ) ≤ (τ / (1 + 2 * τ)) * ‖(R b : ℂ)‖ ^ 2 := by
            nlinarith [div_nonneg hτ.le (by linarith : (0 : ℝ) ≤ 1 + 2 * τ)]
          linarith
        have hcmp : (2 * τ + τ ^ 2) / (1 + 3 * τ + τ ^ 2) ≤ τ / (1 + τ) + τ / (1 + 2 * τ) := by
          have hd1 : 0 < 1 + τ := by linarith
          have hd2 : 0 < 1 + 2 * τ := by linarith
          have hd3 : 0 < 1 + 3 * τ + τ ^ 2 := by nlinarith
          rw [div_add_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ hd3 (mul_pos hd1 hd2)]
          nlinarith [sq_nonneg τ]
        have hnn : 0 ≤ τ * ‖cprod q (fun n => (R n : ℂ)) (b - a)‖ ^ 2 := by positivity
        rw [hfrac_eq τ hτ]
        linarith

/-! ### 4. Averaging Identity and `> 0.325` Lower Bound -/

/-- Helper: `θ ↦ log(1 + a/(16 sin^2 θ))` is interval-integrable on `0..π/2` for any `a > 0`. -/
lemma intervalIntegrable_log_one_add_tau {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun θ : ℝ => Real.log (1 + a / (16 * Real.sin θ ^ 2))) volume 0 (π / 2) := by
  -- On `(0, π/2]`, `2θ/π ≤ sin θ`, so `0 ≤ log(1 + a/(16 sin^2 θ)) ≤ log(16 (2/π)^2 θ^2 + a) - log(16(2/π)^2) - 2 log θ`.
  set c : ℝ := 16 * (2 / π) ^ 2
  have hc : 0 < c := by positivity
  have hcont_num : Continuous (fun θ : ℝ => Real.log (c * θ ^ 2 + a)) :=
    Continuous.log (by fun_prop) (fun θ => by positivity)
  have hdom : IntervalIntegrable (fun θ : ℝ => Real.log (c * θ ^ 2 + a) - Real.log c - 2 * Real.log θ) volume 0 (π / 2) :=
    ((hcont_num.intervalIntegrable 0 (π / 2)).sub intervalIntegrable_const).sub
      (intervalIntegral.intervalIntegrable_log'.const_mul 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hdom ⊢
  refine Integrable.mono' hdom ?_ ?_
  · have hm : Measurable (fun θ : ℝ => Real.log (1 + a / (16 * Real.sin θ ^ 2))) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hsin_ge : 2 / π * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1.le hθ.2
    have h2pi_θ : 0 < 2 / π * θ := mul_pos (by positivity) hθ.1
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le h2pi_θ hsin_ge
    have hsin2_ge : c * θ ^ 2 ≤ 16 * Real.sin θ ^ 2 := by
      dsimp only [c]
      have h1 : (2 / π * θ) ^ 2 ≤ Real.sin θ ^ 2 := sq_le_sq' (by linarith) hsin_ge
      nlinarith
    have hnn : 0 ≤ Real.log (1 + a / (16 * Real.sin θ ^ 2)) :=
      Real.log_nonneg (by
        have hpos_div : 0 ≤ a / (16 * Real.sin θ ^ 2) :=
          div_nonneg ha.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (Real.sin θ)))
        linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hcθ2 : 0 < c * θ ^ 2 := mul_pos hc (sq_pos_of_pos hθ.1)
    have hle : 1 + a / (16 * Real.sin θ ^ 2) ≤ 1 + a / (c * θ ^ 2) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left ha.le hcθ2 hsin2_ge)
    have hrat : 1 + a / (c * θ ^ 2) = (c * θ ^ 2 + a) / (c * θ ^ 2) := by
      have hθ0 : θ ≠ 0 := hθ.1.ne'
      field_simp [hc.ne', hθ0]
    have hpos_lhs : 0 < 1 + a / (16 * Real.sin θ ^ 2) := by
      have hpos_div : 0 < a / (16 * Real.sin θ ^ 2) :=
        div_pos ha (mul_pos (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hsin_pos))
      linarith
    have h1 := Real.log_le_log hpos_lhs hle
    rw [hrat, Real.log_div (by positivity) hcθ2.ne',
      Real.log_mul hc.ne' (sq_pos_of_pos hθ.1).ne', Real.log_pow, Nat.cast_ofNat] at h1
    linarith

/-- Exact averaging identity (`first_limit_initial.tex`):
for `a > 0`, `(2/π) ∫ θ in 0..π/2, (1/2) log(1 + a/(16 sin^2 θ)) = arsinh(√a / 4)`. -/
theorem avg_log_one_add_tau {a : ℝ} (ha : 0 < a) :
    (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), (1 / 2) * Real.log (1 + a / (16 * Real.sin θ ^ 2)) =
      Real.arsinh (√a / 4) := by
  set s := √a / 4
  have hs : 0 < s := by positivity
  set r := s + √(1 + s ^ 2)
  have hr_gt1 : 1 < r := by
    have : 1 < √(1 + s ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_inv : r - r⁻¹ = 2 * s := by
    have hprod : (√(1 + s ^ 2) + s) * (√(1 + s ^ 2) - s) = 1 := by
      have hsq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hinv : r⁻¹ = √(1 + s ^ 2) - s :=
      inv_eq_of_mul_eq_one_right (by dsimp only [r]; linarith)
    dsimp only [r]; linarith
  have hlog_r : Real.log r = Real.arsinh s := by
    unfold Real.arsinh
    congr 1
  -- Pointwise norm identities on `(0, 1)`:
  have hnorm_num : ∀ x : ℝ,
      ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 =
        4 * (Real.sin (π * x) ^ 2 + s ^ 2) := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_im, add_zero]
    have hcos : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
      have := Real.cos_two_mul' (π * x)
      have hsc := Real.cos_sq_add_sin_sq (π * x)
      rw [show 2 * (π * x) = 2 * π * x by ring] at this
      linarith
    have hsc2 := Real.cos_sq_add_sin_sq (2 * π * x)
    have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
    have hdiff_sq : r ^ 2 + (r⁻¹) ^ 2 - 2 = 4 * s ^ 2 := by
      have := congrArg (fun u => u ^ 2) hr_inv
      nlinarith [hrr]
    nlinarith [hcos, hsc2, hrr, hdiff_sq]
  have hnorm_den : ∀ x : ℝ,
      ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 =
        4 * Real.sin (π * x) ^ 2 := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
      have := Real.cos_two_mul' (π * x)
      have hsc := Real.cos_sq_add_sin_sq (π * x)
      rw [show 2 * (π * x) = 2 * π * x by ring] at this
      linarith
    have hsc2 := Real.cos_sq_add_sin_sq (2 * π * x)
    nlinarith [hcos, hsc2]
  -- Evaluate the Mahler measure integrals of `C r - C r⁻¹ * X` and `1 - X`.
  let P_num : ℂ[X] := Polynomial.C (r : ℂ) - Polynomial.C ((r⁻¹ : ℝ) : ℂ) * Polynomial.X
  let P_den : ℂ[X] := 1 - Polynomial.X
  have hP_num_eq : P_num = Polynomial.C (-((r⁻¹ : ℝ) : ℂ)) * (Polynomial.X - Polynomial.C ((r ^ 2 : ℝ) : ℂ)) := by
    dsimp only [P_num]
    have hrr : ((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
      exact_mod_cast (by field_simp [hr_pos.ne'] : r⁻¹ * r ^ 2 = r)
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, hrr, map_neg, map_neg, sub_neg_eq_add, neg_mul,
      add_comm, sub_eq_add_neg]
  have hP_num_ne : P_num ≠ 0 := by
    intro h0; have := congrArg (fun p : ℂ[X] => p.eval 0) h0
    simp only [P_num, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, sub_zero, Polynomial.eval_zero, Complex.ofReal_eq_zero] at this
    linarith
  have hP_den_ne : P_den ≠ 0 := by
    intro h0; have := congrArg (fun p : ℂ[X] => p.eval 0) h0
    simp [P_den] at this
  have hlogM_eq_log_M : ∀ Q : ℂ[X], Q ≠ 0 → Q.logMahlerMeasure = Real.log Q.mahlerMeasure := fun Q hQ => by
    rw [Polynomial.mahlerMeasure, ite_eq_left hQ, Real.log_exp]
  have hM_num : P_num.logMahlerMeasure = Real.log r := by
    rw [hlogM_eq_log_M P_num hP_num_ne, hP_num_eq, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_const, Polynomial.mahlerMeasure_X_sub_C]
    have hnorm_inv : ‖-((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hnorm_r2 : ‖((r ^ 2 : ℝ) : ℂ)‖ = r ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hr_pos)]
    have hmax : max (1 : ℝ) (r ^ 2) = r ^ 2 := max_eq_right (by nlinarith)
    rw [hnorm_inv, hnorm_r2, hmax, show r⁻¹ * r ^ 2 = r by field_simp [hr_pos.ne']]
  have hM_den : P_den.logMahlerMeasure = 0 := by
    have h1 : P_den = Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (1 : ℂ)) := by
      dsimp only [P_den]; simp [sub_eq_add_neg, add_comm]
    rw [hlogM_eq_log_M P_den hP_den_ne, h1, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_const, Polynomial.mahlerMeasure_X_sub_C]
    simp
  -- Convert `logMahlerMeasure` to `∫ x in 0..1` via `circleAverage_def`.
  have hlogM_int : ∀ Q : ℂ[X], Q.logMahlerMeasure =
      ∫ x in (0 : ℝ)..(1 : ℝ), Real.log ‖Q.eval (Complex.exp ((2 * π * x : ℝ) * Complex.I))‖ := fun Q => by
    rw [Polynomial.logMahlerMeasure_def, circleAverage_def, smul_eq_mul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ => Real.log ‖Q.eval (circleMap 0 1 θ)‖) (a := (0 : ℝ)) (b := (1 : ℝ))
      (show 2 * π ≠ 0 by positivity)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
  have hint_num : IntervalIntegrable
      (fun x : ℝ => Real.log ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖) volume 0 1 := by
    have hcont : Continuous (fun x : ℝ =>
        Real.log ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖) := by
      refine Continuous.log ?_ ?_
      · fun_prop
      · intro x
        have hsq := hnorm_num x
        have hpos : 0 < ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 := by
          rw [hsq]; positivity
        exact (sq_pos_iff.mp hpos)
    exact hcont.intervalIntegrable 0 1
  have hint_den : IntervalIntegrable
      (fun x : ℝ => Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖) volume 0 1 := by
    -- Split at `1/2` and compare with `2 * log 2 - (log 4 + log x)`.
    have hhalf1 : IntervalIntegrable
        (fun x : ℝ => Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖) volume 0 (1 / 2) := by
      have hdom : IntervalIntegrable (fun x : ℝ => 2 * Real.log 2 - (Real.log 4 + Real.log x)) volume 0 (1 / 2) :=
        intervalIntegrable_const.sub (intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log')
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hdom ⊢
      refine Integrable.mono' hdom (Measurable.log (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hsin_ge : 2 * x ≤ Real.sin (π * x) := by
        have h := Real.mul_le_sin (mul_nonneg pi_pos.le hx.1.le) (by nlinarith [pi_pos, hx.2])
        have : 2 / π * (π * x) = 2 * x := by field_simp [pi_ne_zero]
        linarith
      have hnorm_eq : ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ = 2 * Real.sin (π * x) := by
        have hsq := hnorm_den x
        have hsin_nn : 0 ≤ Real.sin (π * x) := by linarith [hx.1]
        nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I))]
      rw [hnorm_eq, Real.norm_eq_abs, abs_le]
      have h4x_pos : 0 < 4 * x := by linarith [hx.1]
      have hlog4x : Real.log (4 * x) = Real.log 4 + Real.log x :=
        Real.log_mul (by norm_num) hx.1.ne'
      have hlo : Real.log (4 * x) ≤ Real.log (2 * Real.sin (π * x)) :=
        Real.log_le_log h4x_pos (by linarith)
      have hhi : Real.log (2 * Real.sin (π * x)) ≤ Real.log 2 :=
        Real.log_le_log (by linarith) (by linarith [Real.sin_le_one (π * x)])
      have hlog4x_le : Real.log (4 * x) ≤ Real.log 2 := Real.log_le_log h4x_pos (by linarith [hx.2])
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      exact ⟨by linarith, by linarith⟩
    have hhalf2 : IntervalIntegrable
        (fun x : ℝ => Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖) volume (1 / 2) 1 := by
      have hsub := hhalf1.comp_sub_left 1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hsub
      have hsym_eq : ∀ x : ℝ,
          Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * (1 - x) : ℝ) * Complex.I)‖ =
            Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ := fun x => by
        have h1 : ‖(1 : ℂ) - Complex.exp ((2 * π * (1 - x) : ℝ) * Complex.I)‖ ^ 2 =
            ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 := by
          rw [hnorm_den (1 - x), hnorm_den x, show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
        congr 1
        nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((2 * π * (1 - x) : ℝ) * Complex.I)),
          norm_nonneg ((1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I))]
      exact hsub.symm.congr_ae (Eventually.of_forall hsym_eq)
    exact hhalf1.trans hhalf2
  have hdiff_01 : (∫ x in (0 : ℝ)..(1 : ℝ),
      (Real.log ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ -
        Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖)) = Real.log r := by
    rw [intervalIntegral.integral_sub hint_num hint_den]
    have h1 := hlogM_int P_num
    have h2 := hlogM_int P_den
    simp only [P_num, P_den, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at h1 h2
    linarith [hM_num, hM_den]
  -- Pointwise equality a.e. on `(0, 1)`: `log‖num‖ - log‖den‖ = (1/2) log(1 + a/(16 sin^2(π x)))`.
  have hae_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.log ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ -
        Real.log ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ =
      (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2)) := by
    intro x hx
    have hsin_pos : 0 < Real.sin (π * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (by nlinarith [pi_pos, hx.2])
    have hsin2 : 0 < Real.sin (π * x) ^ 2 := sq_pos_of_pos hsin_pos
    have hnum_pos : 0 < ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ := by
      have hsq := hnorm_num x
      have : 0 < ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 := by
        rw [hsq]; positivity
      exact norm_pos_iff.mpr (by intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at this; exact this.false)
    have hden_pos : 0 < ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ := by
      have hsq := hnorm_den x
      have : 0 < ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 := by
        rw [hsq]; positivity
      exact norm_pos_iff.mpr (by intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at this; exact this.false)
    have hs2 : s ^ 2 = a / 16 := by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt ha.le]; norm_num
    have hratio : ‖(r : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 /
        ‖(1 : ℂ) - Complex.exp ((2 * π * x : ℝ) * Complex.I)‖ ^ 2 =
        1 + a / (16 * Real.sin (π * x) ^ 2) := by
      rw [hnorm_num x, hnorm_den x, hs2]
      field_simp [hsin2.ne']
    rw [← hratio, Real.log_div (sq_pos_of_pos hnum_pos).ne' (sq_pos_of_pos hden_pos).ne',
      Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    ring
  have hae_ne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hint_sub : IntervalIntegrable
      (fun x : ℝ => (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2))) volume 0 1 := by
    refine (hint_num.sub hint_den).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_ne1] with x hx hx1
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact hae_eq x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  have h01_eq : (∫ x in (0 : ℝ)..(1 : ℝ),
      (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2))) = Real.log r := by
    rw [← hdiff_01]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne1] with x hx1 hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact (hae_eq x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩).symm
  -- Split `[0, 1]` at `1/2` and substitute `θ = π * x`.
  have hint_0_half : IntervalIntegrable
      (fun x : ℝ => (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2))) volume 0 (1 / 2) :=
    hint_sub.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint_half_1 : IntervalIntegrable
      (fun x : ℝ => (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2))) volume (1 / 2) 1 :=
    hint_sub.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_half hint_half_1] at h01_eq
  have hsym : (∫ x in (1 / 2 : ℝ)..(1 : ℝ),
      (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2))) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x => (1 / 2) * Real.log (1 + a / (16 * Real.sin (π * x) ^ 2))) (1 : ℝ)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
  rw [hsym, ← two_mul] at h01_eq
  have hch := intervalIntegral.integral_comp_mul_left
    (fun θ => (1 / 2) * Real.log (1 + a / (16 * Real.sin θ ^ 2)))
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) pi_ne_zero
  simp only [mul_zero, smul_eq_mul, show π * (1 / 2) = π / 2 by ring] at hch
  rw [hch] at h01_eq
  rw [← hlog_r, ← h01_eq]
  ring

/-- The averaged three-term rational lower bound strictly exceeds `0.325`. -/
theorem avg_three_term_gt :
    (325 : ℝ) / 1000 <
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2),
        (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
          5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
          (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2)) := by
  -- Locate the 3 roots of `p(y) = y^3 - 6 y^2 + 5 y - 1` by IVT.
  let p : ℝ → ℝ := fun y => y ^ 3 - 6 * y ^ 2 + 5 * y - 1
  have hp_cont : Continuous p := by fun_prop
  have hex1 : ∃ r₁ ∈ Set.Icc ((30797 : ℝ) / 100000) ((30798 : ℝ) / 100000), p r₁ = 0 := by
    have h := intermediate_value_Icc (by norm_num : (30797 : ℝ) / 100000 ≤ 30798 / 100000) hp_cont.continuousOn
    exact h ⟨by dsimp only [p]; norm_num, by dsimp only [p]; norm_num⟩
  have hex2 : ∃ r₂ ∈ Set.Icc ((64310 : ℝ) / 100000) ((64311 : ℝ) / 100000), p r₂ = 0 := by
    have h := intermediate_value_Icc' (by norm_num : (64310 : ℝ) / 100000 ≤ 64311 / 100000) hp_cont.continuousOn
    exact h ⟨by dsimp only [p]; norm_num, by dsimp only [p]; norm_num⟩
  have hex3 : ∃ r₃ ∈ Set.Icc ((504891 : ℝ) / 100000) ((504892 : ℝ) / 100000), p r₃ = 0 := by
    have h := intermediate_value_Icc (by norm_num : (504891 : ℝ) / 100000 ≤ 504892 / 100000) hp_cont.continuousOn
    exact h ⟨by dsimp only [p]; norm_num, by dsimp only [p]; norm_num⟩
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := hex1
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := hex2
  obtain ⟨r₃, hr₃_mem, hr₃⟩ := hex3
  have hr12 : r₁ ≠ r₂ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have hr13 : r₁ ≠ r₃ := by linarith [hr₁_mem.2, hr₃_mem.1]
  have hr23 : r₂ ≠ r₃ := by linarith [hr₂_mem.2, hr₃_mem.1]
  -- Vieta identities for `r₁, r₂, r₃`:
  have hvieta1 : r₁ + r₂ + r₃ = 6 := by
    have h12 : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 6 * (r₁ + r₂) + 5) = 0 := by
      dsimp only [p] at hr₁ hr₂; linear_combination hr₁ - hr₂
    have h13 : (r₁ - r₃) * (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - 6 * (r₁ + r₃) + 5) = 0 := by
      dsimp only [p] at hr₁ hr₃; linear_combination hr₁ - hr₃
    have q12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 6 * (r₁ + r₂) + 5 = 0 :=
      (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hr12)
    have q13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - 6 * (r₁ + r₃) + 5 = 0 :=
      (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr hr13)
    have h23 : (r₂ - r₃) * (r₁ + r₂ + r₃ - 6) = 0 := by linear_combination q12 - q13
    linarith [(mul_eq_zero.mp h23).resolve_left (sub_ne_zero.mpr hr23)]
  have hvieta2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 5 := by
    have h12 : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 6 * (r₁ + r₂) + 5) = 0 := by
      dsimp only [p] at hr₁ hr₂; linear_combination hr₁ - hr₂
    have q12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 6 * (r₁ + r₂) + 5 = 0 :=
      (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hr12)
    linear_combination -q12 + (r₁ + r₂) * hvieta1
  have hvieta3 : r₁ * r₂ * r₃ = 1 := by
    dsimp only [p] at hr₁
    linear_combination hr₁ - r₁ ^ 2 * hvieta1 + r₁ * hvieta2
  -- Quadratic roots `n₁ = (3 - √5) / 2`, `n₂ = (3 + √5) / 2`.
  set n₁ : ℝ := (3 - √5) / 2
  set n₂ : ℝ := (3 + √5) / 2
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_lo : (223606 : ℝ) / 100000 ≤ √5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hrt5_hi : √5 ≤ (223608 : ℝ) / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn1_pos : 0 < n₁ := by dsimp only [n₁]; linarith
  have hn2_pos : 0 < n₂ := by dsimp only [n₂]; linarith
  have hr1_pos : 0 < r₁ := by linarith [hr₁_mem.1]
  have hr2_pos : 0 < r₂ := by linarith [hr₂_mem.1]
  have hr3_pos : 0 < r₃ := by linarith [hr₃_mem.1]
  -- Factor the rational function for all `θ ∈ (0, π/2)`.
  have hfac : ∀ θ : ℝ, 0 < Real.sin θ ^ 2 →
      (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
          5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
          (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2)) =
        (1 / 2) * Real.log (1 + r₁ / (16 * Real.sin θ ^ 2)) +
        (1 / 2) * Real.log (1 + r₂ / (16 * Real.sin θ ^ 2)) +
        (1 / 2) * Real.log (1 + r₃ / (16 * Real.sin θ ^ 2)) -
        (1 / 2) * Real.log (1 + n₁ / (16 * Real.sin θ ^ 2)) -
        (1 / 2) * Real.log (1 + n₂ / (16 * Real.sin θ ^ 2)) := by
    intro θ hsin
    set t := 1 / (16 * Real.sin θ ^ 2)
    have ht_pos : 0 < t := by positivity
    have hnum : 1 + 6 * t + 5 * t ^ 2 + t ^ 3 = (1 + r₁ * t) * (1 + r₂ * t) * (1 + r₃ * t) := by
      linear_combination -t * hvieta1 - t ^ 2 * hvieta2 - t ^ 3 * hvieta3
    have hden : 1 + 3 * t + t ^ 2 = (1 + n₁ * t) * (1 + n₂ * t) := by
      dsimp only [n₁, n₂]; nlinarith [hsq5]
    have hm1 : 1 + r₁ * t = 1 + r₁ / (16 * Real.sin θ ^ 2) := by dsimp only [t]; ring
    have hm2 : 1 + r₂ * t = 1 + r₂ / (16 * Real.sin θ ^ 2) := by dsimp only [t]; ring
    have hm3 : 1 + r₃ * t = 1 + r₃ / (16 * Real.sin θ ^ 2) := by dsimp only [t]; ring
    have hm4 : 1 + n₁ * t = 1 + n₁ / (16 * Real.sin θ ^ 2) := by dsimp only [t]; ring
    have hm5 : 1 + n₂ * t = 1 + n₂ / (16 * Real.sin θ ^ 2) := by dsimp only [t]; ring
    rw [hnum, hden, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), hm1, hm2, hm3, hm4, hm5]
    ring
  have hi1 := (intervalIntegrable_log_one_add_tau hr1_pos).const_mul (1 / 2 : ℝ)
  have hi2 := (intervalIntegrable_log_one_add_tau hr2_pos).const_mul (1 / 2 : ℝ)
  have hi3 := (intervalIntegrable_log_one_add_tau hr3_pos).const_mul (1 / 2 : ℝ)
  have hi4 := (intervalIntegrable_log_one_add_tau hn1_pos).const_mul (1 / 2 : ℝ)
  have hi5 := (intervalIntegrable_log_one_add_tau hn2_pos).const_mul (1 / 2 : ℝ)
  have hint_eq : (∫ θ in (0 : ℝ)..(π / 2),
      (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
          5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
          (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2))) =
      (∫ θ in (0 : ℝ)..(π / 2), (1 / 2) * Real.log (1 + r₁ / (16 * Real.sin θ ^ 2))) +
      (∫ θ in (0 : ℝ)..(π / 2), (1 / 2) * Real.log (1 + r₂ / (16 * Real.sin θ ^ 2))) +
      (∫ θ in (0 : ℝ)..(π / 2), (1 / 2) * Real.log (1 + r₃ / (16 * Real.sin θ ^ 2))) -
      (∫ θ in (0 : ℝ)..(π / 2), (1 / 2) * Real.log (1 + n₁ / (16 * Real.sin θ ^ 2))) -
      (∫ θ in (0 : ℝ)..(π / 2), (1 / 2) * Real.log (1 + n₂ / (16 * Real.sin θ ^ 2))) := by
    have hcongr : (∫ θ in (0 : ℝ)..(π / 2),
        (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
            5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
            (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2))) =
        ∫ θ in (0 : ℝ)..(π / 2),
          ((1 / 2) * Real.log (1 + r₁ / (16 * Real.sin θ ^ 2)) +
           (1 / 2) * Real.log (1 + r₂ / (16 * Real.sin θ ^ 2)) +
           (1 / 2) * Real.log (1 + r₃ / (16 * Real.sin θ ^ 2)) -
           (1 / 2) * Real.log (1 + n₁ / (16 * Real.sin θ ^ 2)) -
           (1 / 2) * Real.log (1 + n₂ / (16 * Real.sin θ ^ 2))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
      exact hfac θ (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])))
    rw [hcongr,
      intervalIntegral.integral_sub (((hi1.add hi2).add hi3).sub hi4) hi5,
      intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2]
  rw [hint_eq, mul_sub, mul_sub, mul_add, mul_add,
    avg_log_one_add_tau hr1_pos, avg_log_one_add_tau hr2_pos, avg_log_one_add_tau hr3_pos,
    avg_log_one_add_tau hn1_pos, avg_log_one_add_tau hn2_pos]
  exact three_term_roots_bound hr₁_mem.1 hr₂_mem.1 hr₃_mem.1
    hn1_pos.le (by dsimp only [n₁]; linarith) hn2_pos.le (by dsimp only [n₂]; linarith)

/-! ### 5. Fubini Identity Relating `arsinh(|D|/(4|A|))` to `log(|A|^2 + τ|D|^2)` -/

/-- Polymorphic measurability helper for `θ ↦ (1/2) ∫ x, log(|fA x|^2 + τ(θ) |fD x|^2 + ε)`
to avoid unfolding `Torus s` during typeclass synthesis. -/
private lemma aestronglyMeasurable_integral_log_quad {α : Type*} [TopologicalSpace α]
    [MeasureSpace α] [BorelSpace α] [IsFiniteMeasure (volume : Measure α)]
    {fA fD : α → ℂ} (hA : Continuous fA) (hD : Continuous fD) (ε : ℝ) (μθ : Measure ℝ) :
    AEStronglyMeasurable (fun θ : ℝ => (1 / 2 : ℝ) * ∫ x : α,
      Real.log (‖fA x‖ ^ 2 + (1 / (16 * Real.sin θ ^ 2)) * ‖fD x‖ ^ 2 + ε)) μθ := by
  have hm : Measurable (fun p : ℝ × α =>
      Real.log (‖fA p.2‖ ^ 2 + (1 / (16 * Real.sin p.1 ^ 2)) * ‖fD p.2‖ ^ 2 + ε)) := by
    have h1 : Measurable (fun p : ℝ × α => ‖fA p.2‖ ^ 2) := ((hA.comp continuous_snd).norm.pow 2).measurable
    have h2 : Measurable (fun p : ℝ × α => ‖fD p.2‖ ^ 2) := ((hD.comp continuous_snd).norm.pow 2).measurable
    have h3 : Measurable (fun p : ℝ × α => 1 / (16 * Real.sin p.1 ^ 2)) :=
      measurable_const.div (measurable_const.mul ((Real.continuous_sin.comp continuous_fst).pow 2).measurable)
    exact ((h1.add (h3.mul h2)).add measurable_const).log
  exact (hm.stronglyMeasurable.integral_prod_right'.const_mul (1 / 2)).aestronglyMeasurable

/-- Polymorphic measurability helper for `θ ↦ (1/2) ∫ x, log(|fA x|^2 + τ(θ) |fD x|^2)`. -/
private lemma aestronglyMeasurable_integral_log_quad0 {α : Type*} [TopologicalSpace α]
    [MeasureSpace α] [BorelSpace α] [IsFiniteMeasure (volume : Measure α)]
    {fA fD : α → ℂ} (hA : Continuous fA) (hD : Continuous fD) (μθ : Measure ℝ) :
    AEStronglyMeasurable (fun θ : ℝ => (1 / 2 : ℝ) * ∫ x : α,
      Real.log (‖fA x‖ ^ 2 + (1 / (16 * Real.sin θ ^ 2)) * ‖fD x‖ ^ 2)) μθ := by
  have hm : Measurable (fun p : ℝ × α =>
      Real.log (‖fA p.2‖ ^ 2 + (1 / (16 * Real.sin p.1 ^ 2)) * ‖fD p.2‖ ^ 2)) := by
    have h1 : Measurable (fun p : ℝ × α => ‖fA p.2‖ ^ 2) := ((hA.comp continuous_snd).norm.pow 2).measurable
    have h2 : Measurable (fun p : ℝ × α => ‖fD p.2‖ ^ 2) := ((hD.comp continuous_snd).norm.pow 2).measurable
    have h3 : Measurable (fun p : ℝ × α => 1 / (16 * Real.sin p.1 ^ 2)) :=
      measurable_const.div (measurable_const.mul ((Real.continuous_sin.comp continuous_fst).pow 2).measurable)
    exact (h1.add (h3.mul h2)).log
  exact (hm.stronglyMeasurable.integral_prod_right'.const_mul (1 / 2)).aestronglyMeasurable

/-- Polymorphic measurability helper for `x ↦ (1/2) log(1 + (|fD x| / |fA x|)^2 / c)`. -/
private lemma aestronglyMeasurable_log_ratio {α : Type*} [TopologicalSpace α]
    [MeasureSpace α] [BorelSpace α] {fA fD : α → ℂ} (hA : Continuous fA) (hD : Continuous fD) (c : ℝ) :
    AEStronglyMeasurable (fun x : α => (1 / 2 : ℝ) * Real.log (1 + (‖fD x‖ / ‖fA x‖) ^ 2 / c)) volume := by
  have hm : Measurable (fun x : α => (1 / 2 : ℝ) * Real.log (1 + (‖fD x‖ / ‖fA x‖) ^ 2 / c)) :=
    ((measurable_const.add (((hD.norm.measurable.div hA.norm.measurable).pow_const 2).div_const c)).log).const_mul (1 / 2)
  exact hm.aestronglyMeasurable

/-- For any nonzero `A, D : Laurent (Index s)`,
`logMeasure A + ∫ x : Torus s, arsinh(|D(x)|/(4|A(x)|)) = (2/π) ∫ θ in 0..π/2, (1/2) ∫ x, log(|A(x)|^2 + τ(θ)|D(x)|^2)`,
and the outer integrand is interval-integrable on `0..π/2`. -/
lemma fubini_arsinh_eq_avg_log {s : ℕ} {A D : Manuscript.D23.Laurent (Manuscript.D23.Index s)}
    (hA : A ≠ 0) :
    Manuscript.D23.logMeasure A +
      ∫ x : Torus s, Real.arsinh (‖Manuscript.D23.torusEval D x‖ / (4 * ‖Manuscript.D23.torusEval A x‖)) =
    (2 / π) * ∫ θ in (0 : ℝ)..(π / 2),
      (1 / 2) * ∫ x : Torus s,
        Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
          (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2) := by
  have hA_int := (Manuscript.D23.log_integrable hA).1
  have hA_ae := (Manuscript.D23.log_integrable hA).2
  let M_AD : ℝ := ‖Manuscript.D23.torusEval A‖ ^ 2 + ‖Manuscript.D23.torusEval D‖ ^ 2 + 1
  have hM_ge1 : 1 ≤ M_AD := by dsimp only [M_AD]; linarith [sq_nonneg ‖Manuscript.D23.torusEval A‖, sq_nonneg ‖Manuscript.D23.torusEval D‖]
  -- Define `f(θ, x) = (1/2) * log (1 + (|D(x)|/|A(x)|)^2 / (16 sin^2 θ))`.
  let f : ℝ × Torus s → ℝ := fun p =>
    (1 / 2) * Real.log (1 + (‖Manuscript.D23.torusEval D p.2‖ / ‖Manuscript.D23.torusEval A p.2‖) ^ 2 /
      (16 * Real.sin p.1 ^ 2))
  let μθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  have hf_meas : AEStronglyMeasurable f (μθ.prod volume) := by
    have hD_m : Measurable (fun p : ℝ × Torus s => ‖Manuscript.D23.torusEval D p.2‖) :=
      ((Manuscript.D23.torusEval D).continuous.comp continuous_snd).norm.measurable
    have hA_m : Measurable (fun p : ℝ × Torus s => ‖Manuscript.D23.torusEval A p.2‖) :=
      ((Manuscript.D23.torusEval A).continuous.comp continuous_snd).norm.measurable
    have hs_m : Measurable (fun p : ℝ × Torus s => 16 * Real.sin p.1 ^ 2) :=
      (continuous_const.mul ((Real.continuous_sin.comp continuous_fst).pow 2)).measurable
    exact (Measurable.const_mul (Measurable.log (measurable_const.add
      (((hD_m.div hA_m).pow_const 2).div hs_m))) _).aestronglyMeasurable
  -- Dominate `|f(θ, x)| = f(θ, x)` by an integrable sum `g₁(θ) + g₂(x)` via `integrable_prod_iff`.
  let g₁ : ℝ → ℝ := fun θ => (1 / 2) * Real.log (1 + 1 / (16 * Real.sin θ ^ 2))
  let g₂ : Torus s → ℝ := fun x => (1 / 2) * (Real.log M_AD - 2 * Real.log ‖Manuscript.D23.torusEval A x‖)
  have hg₁_int : Integrable g₁ μθ := by
    have hi := (intervalIntegrable_log_one_add_tau (by norm_num : (0 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)).mp hi
  have hg₂_int : Integrable g₂ volume :=
    ((integrable_const _).sub (hA_int.const_mul 2)).const_mul (1 / 2)
  have hpt_dom : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2), ∀ x : Torus s, ‖Manuscript.D23.torusEval A x‖ ≠ 0 →
      ‖f (θ, x)‖ ≤ g₁ θ + g₂ x := by
    intro θ hθ x hxA
    have hsin : 0 < Real.sin θ ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    have hposA : 0 < ‖Manuscript.D23.torusEval A x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hxA)
    have hf_nn : 0 ≤ f (θ, x) := by
      dsimp only [f]
      refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
      have : 0 ≤ (‖Manuscript.D23.torusEval D x‖ / ‖Manuscript.D23.torusEval A x‖) ^ 2 /
          (16 * Real.sin θ ^ 2) := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
    set u := (‖Manuscript.D23.torusEval D x‖ / ‖Manuscript.D23.torusEval A x‖) ^ 2
    set v := 1 / (16 * Real.sin θ ^ 2)
    have hprod : 1 + u * v ≤ (1 + v) * (1 + u) := by
      have : 0 ≤ u := by positivity
      have : 0 ≤ v := by positivity
      nlinarith
    have h1u : 1 + u ≤ M_AD / ‖Manuscript.D23.torusEval A x‖ ^ 2 := by
      dsimp only [u, M_AD]
      rw [div_pow, one_add_div (sq_pos_of_pos hposA).ne']
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ((Manuscript.D23.torusEval A).norm_coe_le_norm x) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) ((Manuscript.D23.torusEval D).norm_coe_le_norm x) 2
      linarith
    have hlog1 : Real.log (1 + u * v) ≤ Real.log (1 + v) + Real.log (1 + u) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hprod
    have hlog2 : Real.log (1 + u) ≤ Real.log M_AD - 2 * Real.log ‖Manuscript.D23.torusEval A x‖ := by
      have h := Real.log_le_log (by positivity) h1u
      rwa [Real.log_div (by positivity) (sq_pos_of_pos hposA).ne', Real.log_pow, Nat.cast_ofNat] at h
    have huv : u * v = (‖Manuscript.D23.torusEval D x‖ / ‖Manuscript.D23.torusEval A x‖) ^ 2 /
        (16 * Real.sin θ ^ 2) := by dsimp only [v]; ring
    dsimp only [f, g₁, g₂]
    rw [← huv]
    linarith
  have hf_int : Integrable f (μθ.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hf_meas]
    have hslice : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2), Integrable (fun x : Torus s => f (θ, x)) volume := by
      intro θ hθ
      refine Integrable.mono' ((integrable_const (g₁ θ)).add hg₂_int)
        (aestronglyMeasurable_log_ratio (Manuscript.D23.torusEval A).continuous
          (Manuscript.D23.torusEval D).continuous (16 * Real.sin θ ^ 2)) ?_
      filter_upwards [hA_ae] with x hxA
      exact hpt_dom θ hθ x hxA
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hslice θ hθ
    · refine Integrable.mono' (hg₁_int.add (integrable_const (∫ x : Torus s, g₂ x)))
        hf_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hadd : Integrable (fun x : Torus s => g₁ θ + g₂ x) volume :=
        (integrable_const (g₁ θ)).add hg₂_int
      have hmono := integral_mono_ae (hslice θ hθ).norm hadd (by
        filter_upwards [hA_ae] with x hxA
        exact hpt_dom θ hθ x hxA)
      rw [integral_add (integrable_const (g₁ θ)) hg₂_int, integral_const, probReal_univ, one_smul] at hmono
      exact hmono
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun θ x => f (θ, x)) (hf_int : Integrable (Function.uncurry fun θ x => f (θ, x)) (μθ.prod volume))
  -- Evaluate the left side of `hswap` (integrating in `θ` first via `avg_log_one_add_tau`).
  have hlhs : (2 / π) * ∫ x : Torus s, ∫ θ, f (θ, x) ∂μθ =
      ∫ x : Torus s, Real.arsinh (‖Manuscript.D23.torusEval D x‖ / (4 * ‖Manuscript.D23.torusEval A x‖)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hA_ae] with x hxA
    have hIoc_x : (∫ θ, f (θ, x) ∂μθ) = ∫ θ in (0 : ℝ)..(π / 2), f (θ, x) :=
      (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)).symm
    rw [hIoc_x]
    by_cases hxD : ‖Manuscript.D23.torusEval D x‖ = 0
    · simp only [f, hxD, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.log_one,
        mul_zero, intervalIntegral.integral_zero, Real.arsinh_zero]
    · have hposA : 0 < ‖Manuscript.D23.torusEval A x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hxA)
      have hposD : 0 < ‖Manuscript.D23.torusEval D x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hxD)
      have ha : 0 < (‖Manuscript.D23.torusEval D x‖ / ‖Manuscript.D23.torusEval A x‖) ^ 2 := by positivity
      have havg := avg_log_one_add_tau ha
      rw [Real.sqrt_sq (div_nonneg hposD.le hposA.le), div_div, mul_comm ‖Manuscript.D23.torusEval A x‖ 4] at havg
      exact havg
  -- Evaluate the right side of `hswap` (adding `logMeasure A`).
  have hrhs : Manuscript.D23.logMeasure A + (2 / π) * ∫ θ, (∫ x : Torus s, f (θ, x)) ∂μθ =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2),
        (1 / 2) * ∫ x : Torus s,
          Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
            (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2) := by
    have hconst : Manuscript.D23.logMeasure A =
        (2 / π) * ∫ _θ, Manuscript.D23.logMeasure A ∂μθ := by
      rw [integral_const]
      have hmeas_Ioc : μθ.real Set.univ = π / 2 := by
        dsimp only [μθ]
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
      rw [hmeas_Ioc, smul_eq_mul]
      field_simp [pi_ne_zero]
    have hfx_int : Integrable (fun θ => ∫ x : Torus s, f (θ, x)) μθ := hf_int.integral_prod_left
    conv_lhs => rw [hconst]
    rw [← mul_add, ← integral_add (integrable_const _) hfx_int]
    have hIoc_eq : (∫ θ in (0 : ℝ)..(π / 2),
          (1 / 2) * ∫ x : Torus s,
            Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
              (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2)) =
        (∫ θ, ((1 / 2) * ∫ x : Torus s,
            Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
              (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2)) ∂μθ) :=
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)
    rw [hIoc_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hf_int.prod_right_ae] with θ hθ hfθ
    have hsin : 0 < Real.sin θ ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    have hlogA_eq : Manuscript.D23.logMeasure A = ∫ x : Torus s, Real.log ‖Manuscript.D23.torusEval A x‖ := rfl
    rw [← integral_const_mul, hlogA_eq, ← integral_add hA_int hfθ]
    refine integral_congr_ae ?_
    filter_upwards [hA_ae] with x hxA
    have hposA : 0 < ‖Manuscript.D23.torusEval A x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hxA)
    have hid : ‖Manuscript.D23.torusEval A x‖ ^ 2 +
        (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2 =
        ‖Manuscript.D23.torusEval A x‖ ^ 2 *
          (1 + (‖Manuscript.D23.torusEval D x‖ / ‖Manuscript.D23.torusEval A x‖) ^ 2 /
            (16 * Real.sin θ ^ 2)) := by
      field_simp [hposA.ne', hsin.ne']
    rw [hid, Real.log_mul (sq_pos_of_pos hposA).ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    dsimp only [f]; ring
  rw [← hlhs, ← hswap, hrhs]

/-! ### 6. Draft 27 Lemma `le:three` (1D and Multivariate) -/

/-- One-variable version of Draft 27 Lemma `le:three`:
if `P, Q : ℤ[X]` satisfy `P.coeff 0 = 1`, `Q.coeff 0 ≠ 0`, `Q` is not `C c * P`,
and `logMeasure (polyToLaurent1 P) + ∫ x, arsinh(|Q|/(4|P|)) < 0.325`,
then `Q = (C s₁ + C s₂ * X^a) * P` for some `a ≥ 1` and `s₁, s₂ ∈ {±1}`. -/
lemma lemma_three_1d {P Q : ℤ[X]} (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 ≠ 0)
    (hnot_mon : ¬ ∃ c : ℤ, Q = Polynomial.C c * P)
    (hlt : Manuscript.D23.logMeasure (polyToLaurent1 P) +
      ∫ x : Torus 1, Real.arsinh (‖Manuscript.D23.torusEval (polyToLaurent1 Q) x‖ /
        (4 * ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖)) < (325 : ℝ) / 1000) :
    ∃ (a : ℕ) (s₁ s₂ : ℤ), 1 ≤ a ∧ |s₁| = 1 ∧ |s₂| = 1 ∧
      Q = (Polynomial.C s₁ + Polynomial.C s₂ * Polynomial.X ^ a) * P := by
  -- Possibly negate `Q` so that `1 ≤ Q'.coeff 0`.
  set ε : ℤ := if 0 < Q.coeff 0 then 1 else -1
  have hε_abs : |ε| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hε_sq : ε * ε = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  set Q' : ℤ[X] := Polynomial.C ε * Q
  have hQ'0 : 1 ≤ Q'.coeff 0 := by
    dsimp only [Q', ε]; rw [Polynomial.coeff_C_mul]; split_ifs with h <;> omega
  have hQ'_norm : ∀ x : Torus 1,
      ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ =
        ‖Manuscript.D23.torusEval (polyToLaurent1 Q) x‖ := fun x => by
    rw [torusEval_polyToLaurent1, torusEval_polyToLaurent1]
    dsimp only [Q']
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
    have h1 : ‖(Int.castRingHom ℂ) ε‖ = 1 := by
      simp only [eq_intCast, Complex.norm_intCast]; exact_mod_cast hε_abs
    rw [h1, one_mul]
  have hlt' : Manuscript.D23.logMeasure (polyToLaurent1 P) +
      ∫ x : Torus 1, Real.arsinh (‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ /
        (4 * ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖)) < (325 : ℝ) / 1000 := by
    simpa only [hQ'_norm] using hlt
  set R := formalQuotZ P Q'
  have hR0 : R 0 = Q'.coeff 0 := by
    have := formalQuotZ_spec (Q := Q') hP0 0
    simpa [hP0] using this
  have hR0_ge1 : 1 ≤ R 0 := hR0.symm ▸ hQ'0
  have hR_not_mon : ∃ k ≥ 1, R k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot_mon
    refine ⟨ε * R 0, ?_⟩
    have hQ'_eq : Q' = Polynomial.C (R 0) * P := by
      ext n
      rw [← formalQuotZ_spec (Q := Q') hP0 n, Polynomial.coeff_C_mul]
      rw [Finset.sum_eq_single n]
      · rw [Nat.sub_self, mul_comm]
      · intro k hk hkn
        have hpos : 1 ≤ n - k := by rw [Finset.mem_range] at hk; omega
        change P.coeff k * R (n - k) = 0
        rw [hall (n - k) hpos, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
    have hQ_eq : Q = Polynomial.C ε * Q' := by
      dsimp only [Q']; rw [← mul_assoc, ← Polynomial.C_mul, hε_sq, map_one, one_mul]
    rw [hQ_eq, hQ'_eq, ← mul_assoc, ← Polynomial.C_mul]
  -- If `R` is not a signed binomial `1 ± z^a`, contradict `hlt'` via `varform_lower_bound` + `avg_three_term_gt`.
  have hbin : R 0 = 1 ∧ ∃ a ≥ 1, |R a| = 1 ∧ ∀ k, k ≠ 0 → k ≠ a → R k = 0 := by
    by_contra hnot_bin
    obtain ⟨S, hS⟩ := three_term_quad_bound hR0_ge1 hR_not_mon hnot_bin
    have hP₁_ne : polyToLaurent1 P ≠ 0 := by
      intro h0
      have hc := congrArg (fun T : Manuscript.D23.Laurent (Manuscript.D23.Index 1) => T.coeff (idx1 ((0 : ℕ) : ℤ))) h0
      rw [polyToLaurent1_coeff_nat P 0, hP0] at hc
      exact one_ne_zero hc
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2),
        (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
          5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
          (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2)) ≤
        (1 / 2) * ∫ x : Torus 1,
          Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
            (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2) := by
      intro θ hθ
      have hsin : 0 < Real.sin θ ^ 2 :=
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
      set τ := 1 / (16 * Real.sin θ ^ 2)
      have hτ : 0 < τ := by positivity
      have hv := varform_lower_bound hP0 hτ S (hS τ hτ)
      have hrat_pos : 0 < (1 + 6 * τ + 5 * τ ^ 2 + τ ^ 3) / (1 + 3 * τ + τ ^ 2) := by positivity
      have hlog := Real.log_le_log hrat_pos hv
      rw [Real.log_exp] at hlog
      linarith
    -- Both sides are interval-integrable on `0..π/2`.
    have hint_L : IntervalIntegrable (fun θ : ℝ =>
        (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
          5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
          (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2))) volume 0 (π / 2) := by
      -- Dominated by `0 ≤ L(θ) ≤ (1/2) log(1 + 6τ + ... )`? Even simpler: upper bounded by `(1/2) log(1 + 6τ)`!
      have hhi := (intervalIntegrable_log_one_add_tau (by norm_num : (0 : ℝ) < 6)).const_mul (1 / 2 : ℝ)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hhi ⊢
      refine Integrable.mono' hhi ?_ ?_
      · have hm : Measurable (fun θ : ℝ =>
            (1 / 2) * Real.log ((1 + 6 * (1 / (16 * Real.sin θ ^ 2)) +
              5 * (1 / (16 * Real.sin θ ^ 2)) ^ 2 + (1 / (16 * Real.sin θ ^ 2)) ^ 3) /
              (1 + 3 * (1 / (16 * Real.sin θ ^ 2)) + (1 / (16 * Real.sin θ ^ 2)) ^ 2))) := by
          fun_prop
        exact hm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hsin : 0 < Real.sin θ ^ 2 :=
          sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
        set τ := 1 / (16 * Real.sin θ ^ 2)
        have hτ : 0 < τ := by positivity
        have hge1 : 1 ≤ (1 + 6 * τ + 5 * τ ^ 2 + τ ^ 3) / (1 + 3 * τ + τ ^ 2) := by
          rw [one_le_div (by positivity)]; nlinarith [sq_nonneg τ]
        have hle6 : (1 + 6 * τ + 5 * τ ^ 2 + τ ^ 3) / (1 + 3 * τ + τ ^ 2) ≤ 1 + 6 * τ := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg τ]
        have hnn : 0 ≤ (1 / 2) * Real.log ((1 + 6 * τ + 5 * τ ^ 2 + τ ^ 3) / (1 + 3 * τ + τ ^ 2)) :=
          mul_nonneg (by norm_num) (Real.log_nonneg hge1)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have h6eq : 1 + 6 * τ = 1 + 6 / (16 * Real.sin θ ^ 2) := by dsimp only [τ]; ring
        rw [← h6eq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle6) (by norm_num)
    have hint_R : IntervalIntegrable (fun θ : ℝ =>
        (1 / 2) * ∫ x : Torus 1,
          Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
            (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2))
        volume 0 (π / 2) := by
      -- Bounded below by `logMeasure (polyToLaurent1 P)` and above by `(1/2) log(M_0 + M_1 * τ)`.
      let M₀ : ℝ := ‖Manuscript.D23.torusEval (polyToLaurent1 P)‖ ^ 2 + 1
      let M₁ : ℝ := ‖Manuscript.D23.torusEval (polyToLaurent1 Q')‖ ^ 2 + 1
      have hM₀ : 1 ≤ M₀ := by dsimp only [M₀]; linarith [sq_nonneg ‖Manuscript.D23.torusEval (polyToLaurent1 P)‖]
      have hM₁ : 1 ≤ M₁ := by dsimp only [M₁]; linarith [sq_nonneg ‖Manuscript.D23.torusEval (polyToLaurent1 Q')‖]
      have hhi := (intervalIntegrable_log_one_add_tau (a := M₁ / M₀) (by positivity)).const_mul (1 / 2 : ℝ)
      have hdom_int : IntervalIntegrable (fun θ : ℝ =>
          |Manuscript.D23.logMeasure (polyToLaurent1 P)| +
            (1 / 2) * |Real.log M₀| + (1 / 2) * Real.log (1 + (M₁ / M₀) / (16 * Real.sin θ ^ 2))) volume 0 (π / 2) :=
        (intervalIntegrable_const.add intervalIntegrable_const).add hhi
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hdom_int ⊢
      have hA_int := (Manuscript.D23.log_integrable hP₁_ne).1
      have hA_ae := (Manuscript.D23.log_integrable hP₁_ne).2
      refine Integrable.mono' hdom_int
        (aestronglyMeasurable_integral_log_quad0 (Manuscript.D23.torusEval (polyToLaurent1 P)).continuous
          (Manuscript.D23.torusEval (polyToLaurent1 Q')).continuous _) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hsin : 0 < Real.sin θ ^ 2 :=
          sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
        set τ := 1 / (16 * Real.sin θ ^ 2)
        have hτ : 0 < τ := by positivity
        have hlog_int_x : Integrable (fun x : Torus 1 =>
            Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2)) volume := by
          refine Integrable.mono' ((integrable_const (Real.log (M₀ + τ * M₁))).sup (hA_int.const_mul 2).neg) ?_ ?_
          · exact (Measurable.log (Measurable.add
              ((Manuscript.D23.torusEval (polyToLaurent1 P)).continuous.norm.measurable.pow_const 2)
              (measurable_const.mul ((Manuscript.D23.torusEval (polyToLaurent1 Q')).continuous.norm.measurable.pow_const 2)))).aestronglyMeasurable
          · filter_upwards [hA_ae] with x hx
            have hposP : 0 < ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ :=
              norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
            have hlo : 2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ≤
                Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
                  τ * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2) := by
              have h1 := Real.log_le_log (sq_pos_of_pos hposP)
                (le_add_of_nonneg_right (mul_nonneg hτ.le (sq_nonneg ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖)))
              rwa [Real.log_pow, Nat.cast_ofNat] at h1
            have hhi_x : Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
                  τ * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2) ≤
                Real.log (M₀ + τ * M₁) := by
              apply Real.log_le_log (by positivity)
              have h1 := pow_le_pow_left₀ (norm_nonneg _)
                ((Manuscript.D23.torusEval (polyToLaurent1 P)).norm_coe_le_norm x) 2
              have h2 := pow_le_pow_left₀ (norm_nonneg _)
                ((Manuscript.D23.torusEval (polyToLaurent1 Q')).norm_coe_le_norm x) 2
              dsimp only [M₀, M₁]
              nlinarith [hτ]
            rw [Real.norm_eq_abs, abs_le]
            change -(max (Real.log (M₀ + τ * M₁)) (-(2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖))) ≤ _ ∧
              _ ≤ max (Real.log (M₀ + τ * M₁)) (-(2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖))
            have hmr := le_max_right (Real.log (M₀ + τ * M₁)) (-(2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖))
            exact ⟨by linarith, hhi_x.trans (le_max_left _ _)⟩
        have hlo_int : Manuscript.D23.logMeasure (polyToLaurent1 P) ≤
            (1 / 2) * ∫ x : Torus 1,
              Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2) := by
          have h := integral_mono_ae (hA_int.const_mul 2) hlog_int_x (by
            filter_upwards [hA_ae] with x hx
            have hposP : 0 < ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ :=
              norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
            have h1 := Real.log_le_log (sq_pos_of_pos hposP)
              (le_add_of_nonneg_right (mul_nonneg hτ.le (sq_nonneg ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖)))
            rwa [Real.log_pow, Nat.cast_ofNat] at h1)
          rw [integral_const_mul] at h
          change (∫ x : Torus 1, Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖) ≤ _
          linarith
        have hhi_int : (1 / 2) * ∫ x : Torus 1,
              Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval (polyToLaurent1 Q') x‖ ^ 2) ≤
            (1 / 2) * Real.log M₀ + (1 / 2) * Real.log (1 + (M₁ / M₀) / (16 * Real.sin θ ^ 2)) := by
          have h := integral_mono_ae hlog_int_x (integrable_const (Real.log (M₀ + τ * M₁))) (by
            filter_upwards [hA_ae] with x hx
            have hposP : 0 < ‖Manuscript.D23.torusEval (polyToLaurent1 P) x‖ :=
              norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
            apply Real.log_le_log (by positivity)
            have h1 := pow_le_pow_left₀ (norm_nonneg _)
              ((Manuscript.D23.torusEval (polyToLaurent1 P)).norm_coe_le_norm x) 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _)
              ((Manuscript.D23.torusEval (polyToLaurent1 Q')).norm_coe_le_norm x) 2
            dsimp only [M₀, M₁]
            nlinarith [hτ])
          rw [integral_const, probReal_univ, one_smul] at h
          have heq : M₀ + τ * M₁ = M₀ * (1 + (M₁ / M₀) / (16 * Real.sin θ ^ 2)) := by
            dsimp only [τ]; field_simp [(by linarith : (0 : ℝ) < M₀).ne', hsin.ne']
          rw [heq, Real.log_mul (by linarith) (by positivity)] at h
          linarith
        have hlog_nn : 0 ≤ Real.log (1 + (M₁ / M₀) / (16 * Real.sin θ ^ 2)) :=
          Real.log_nonneg (le_add_of_nonneg_right (by positivity))
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le (Manuscript.D23.logMeasure (polyToLaurent1 P)), abs_nonneg (Real.log M₀)],
          by linarith [le_abs_self (Real.log M₀), abs_nonneg (Manuscript.D23.logMeasure (polyToLaurent1 P))]⟩
    have hmono := intervalIntegral.integral_mono_ae_restrict (by positivity : (0 : ℝ) ≤ π / 2)
      hint_L hint_R (by
        have hae0 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := by rw [MeasureTheory.ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae0] with θ hθ hθ0
        exact hpt θ ⟨lt_of_le_of_ne hθ.1 hθ0.symm, hθ.2⟩)
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / π)
    rw [← fubini_arsinh_eq_avg_log hP₁_ne] at hmul
    linarith [avg_three_term_gt, hlt']
  obtain ⟨hR0_1, a, ha_pos, hRa_abs, hR_zero⟩ := hbin
  refine ⟨a, ε, ε * R a, ha_pos, hε_abs, ?_, ?_⟩
  · rw [abs_mul, hε_abs, hRa_abs, one_mul]
  · have hQ'_eq : Q' = (1 + Polynomial.C (R a) * Polynomial.X ^ a) * P := by
      dsimp only [R] at hR0_1 hR_zero ⊢
      ext n
      rw [← formalQuotZ_spec (Q := Q') hP0 n, add_mul, one_mul, Polynomial.coeff_add,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hna
      · have hmem : ({n, n - a} : Finset ℕ) ⊆ Finset.range (n + 1) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
        rw [← Finset.sum_subset hmem]
        · rw [Finset.sum_pair (by omega : n ≠ n - a), Nat.sub_self, hR0_1, mul_one,
            show n - (n - a) = a by omega, mul_comm (P.coeff (n - a)) (formalQuotZ P Q' a)]
        · intro k hk hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hnk0 : n - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
          have hnka : n - k ≠ a := by rw [Finset.mem_range] at hk; omega
          rw [hR_zero (n - k) hnk0 hnka, mul_zero]
      · rw [mul_zero, add_zero, Finset.sum_eq_single n]
        · rw [Nat.sub_self, hR0_1, mul_one]
        · intro k hk hkn
          have hnk0 : n - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
          have hnka : n - k ≠ a := by rw [Finset.mem_range] at hk; omega
          rw [hR_zero (n - k) hnk0 hnka, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
    have hQ_eq : Q = Polynomial.C ε * Q' := by
      dsimp only [Q']; rw [← mul_assoc, ← Polynomial.C_mul, hε_sq, map_one, one_mul]
    rw [hQ_eq, hQ'_eq, ← mul_assoc, mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul]

/-- Base-`n` Kronecker specialization homomorphism `ψ_n : Index s →+ ℤ`. -/
def kroneckerHom (s n : ℕ) : Manuscript.D23.Index s →+ ℤ where
  toFun v := ∑ i : Fin s, ofLex v i * (n : ℤ) ^ (i : ℕ)
  map_zero' := by simp only [ofLex_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  map_add' u v := by
    simp only [ofLex_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Reverse-lexicographic strict order on `Index s`: compares the highest coordinate where `u ≠ v`. -/
private def colexLt {s : ℕ} (u v : Manuscript.D23.Index s) : Prop :=
  ∃ i : Fin s, ofLex u i < ofLex v i ∧ ∀ j : Fin s, i < j → ofLex u j = ofLex v j

private lemma colexLt_irrefl {s : ℕ} (u : Manuscript.D23.Index s) : ¬ colexLt u u := by
  rintro ⟨i, hi, _⟩; exact lt_irrefl _ hi

private lemma colexLt_trans {s : ℕ} {u v w : Manuscript.D23.Index s}
    (h1 : colexLt u v) (h2 : colexLt v w) : colexLt u w := by
  obtain ⟨i₁, hi₁, hhi₁⟩ := h1
  obtain ⟨i₂, hi₂, hhi₂⟩ := h2
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₂, by rw [hhi₁ i₂ hlt]; exact hi₂, fun j hj => by rw [hhi₁ j (lt_trans hlt hj), hhi₂ j hj]⟩
  · refine ⟨i₁, lt_trans hi₁ hi₂, fun j hj => by rw [hhi₁ j hj, hhi₂ j hj]⟩
  · refine ⟨i₁, by rw [← hhi₂ i₁ hgt]; exact hi₁, fun j hj => by rw [hhi₁ j hj, hhi₂ j (lt_trans hgt hj)]⟩

private lemma colexLt_trichotomy {s : ℕ} (u v : Manuscript.D23.Index s) :
    colexLt u v ∨ u = v ∨ colexLt v u := by
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hne : (Finset.univ.filter fun i : Fin s => ofLex u i ≠ ofLex v i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply huv; apply ofLex.injective; ext i
      by_contra h
      have : i ∈ Finset.univ.filter (fun i : Fin s => ofLex u i ≠ ofLex v i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    let S := Finset.univ.filter fun i : Fin s => ofLex u i ≠ ofLex v i
    let i₀ := S.max' hne
    have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hne
    have hi₀_ne : ofLex u i₀ ≠ ofLex v i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hhi : ∀ j : Fin s, i₀ < j → ofLex u j = ofLex v j := fun j hj => by
      by_contra h
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
      exact absurd (Finset.le_max' S j hj_mem) (not_le_of_gt hj)
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hlt, hhi⟩
    · exact Or.inr (Or.inr ⟨i₀, hgt, fun j hj => (hhi j hj).symm⟩)

private lemma kronecker_lt_of_colexLt {s : ℕ} {u v : Manuscript.D23.Index s} (h : colexLt u v) :
    ∀ᶠ n in atTop, kroneckerHom s n u < kroneckerHom s n v := by
  obtain ⟨i₀, hi₀, hhi⟩ := h
  let B : ℕ := 1 + ∑ j : Fin s, (ofLex u j - ofLex v j).natAbs
  filter_upwards [eventually_ge_atTop (B + 1)] with n hn
  have hdiff : kroneckerHom s n v - kroneckerHom s n u =
      ∑ j : Fin s, (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ) := by
    simp only [kroneckerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Finset.sum_sub_distrib, sub_mul]
  have hsub_gt : 0 < kroneckerHom s n v - kroneckerHom s n u := by
    rw [hdiff]
    have hsplit : ∑ j : Fin s, (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ) =
        (ofLex v i₀ - ofLex u i₀) * (n : ℤ) ^ (i₀ : ℕ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
            (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), add_comm]
      congr 1
      symm
      refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩) ?_
      intro j hj hnot
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hjgt : i₀ < j := by
        have : ¬ j < i₀ := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        exact lt_of_le_of_ne (le_of_not_gt this) hjne.symm
      rw [hhi j hjgt, sub_self, zero_mul]
    rw [hsplit]
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hmain : (n : ℤ) ^ (i₀ : ℕ) ≤ (ofLex v i₀ - ofLex u i₀) * (n : ℤ) ^ (i₀ : ℕ) := by
      have h1 : (1 : ℤ) ≤ ofLex v i₀ - ofLex u i₀ := by omega
      nlinarith [pow_nonneg hn_pos.le (i₀ : ℕ)]
    have htail_abs : |∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
        (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)| < (n : ℤ) ^ (i₀ : ℕ) := by
      cases hi0_val : (i₀ : ℕ) with
      | zero =>
        have hempty : Finset.univ.filter (fun j : Fin s => j < i₀) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          exact Nat.zero_le _ |> fun h => by rw [← hi0_val] at h; exact h
        rw [hempty, Finset.sum_empty, abs_zero, pow_zero]
        omega
      | succ m =>
        have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
            (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)| ≤
            ((∑ j : Fin s, (ofLex u j - ofLex v j).natAbs : ℕ) : ℤ) * (n : ℤ) ^ m := by
          calc |∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
                  (ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)|
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
                  |(ofLex v j - ofLex u j) * (n : ℤ) ^ (j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i₀),
                  ((ofLex u j - ofLex v j).natAbs : ℤ) * (n : ℤ) ^ m := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : (j : ℕ) ≤ m := by
                  have := (Finset.mem_filter.mp hj).2
                  have : (j : ℕ) < (i₀ : ℕ) := this
                  omega
                rw [abs_mul, abs_of_nonneg (pow_nonneg hn_pos.le _)]
                have habs : |ofLex v j - ofLex u j| = ((ofLex u j - ofLex v j).natAbs : ℤ) := by
                  rw [← abs_neg, neg_sub, Int.natCast_natAbs]
                rw [habs]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) hjm) (Nat.cast_nonneg _)
            _ ≤ ∑ j : Fin s, ((ofLex u j - ofLex v j).natAbs : ℤ) * (n : ℤ) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ = ((∑ j : Fin s, (ofLex u j - ofLex v j).natAbs : ℕ) : ℤ) * (n : ℤ) ^ m := by
                rw [← Finset.sum_mul, Nat.cast_sum]
        have hlt_n : ((∑ j : Fin s, (ofLex u j - ofLex v j).natAbs : ℕ) : ℤ) < (n : ℤ) := by
          dsimp only [B] at hn; omega
        have hpow_pos : (0 : ℤ) < (n : ℤ) ^ m := pow_pos hn_pos m
        have hpow_succ : (n : ℤ) ^ (m + 1) = (n : ℤ) * (n : ℤ) ^ m := by rw [pow_succ']
        rw [hpow_succ]
        exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_right hlt_n hpow_pos)
    linarith [(abs_lt.mp htail_abs).1]
  omega

private lemma kronecker_avoids (s : ℕ) (v : Manuscript.D23.Index s) (hv : v ≠ 0) :
    ∀ᶠ n in atTop, kroneckerHom s n v ≠ 0 := by
  rcases colexLt_trichotomy 0 v with h1 | h2 | h3
  · filter_upwards [kronecker_lt_of_colexLt h1] with n hn
    rw [map_zero] at hn; exact hn.ne'
  · exact absurd h2.symm hv
  · filter_upwards [kronecker_lt_of_colexLt h3] with n hn
    rw [map_zero] at hn; exact hn.ne

/-- Every nonempty finite set in `Index s` has a `colexLt`-minimum and a `colexLt`-maximum. -/
private lemma exists_colex_min_max {s : ℕ} {S : Finset (Manuscript.D23.Index s)} (hS : S.Nonempty) :
    (∃ vmin ∈ S, ∀ v ∈ S, v ≠ vmin → colexLt vmin v) ∧
    (∃ vmax ∈ S, ∀ v ∈ S, v ≠ vmax → colexLt v vmax) := by
  constructor
  · induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a S ha ih =>
      by_cases hSne : S.Nonempty
      · obtain ⟨vmin, hvmin_mem, hvmin⟩ := ih hSne
        rcases colexLt_trichotomy a vmin with hlt | rfl | hgt
        · refine ⟨a, Finset.mem_insert_self a S, fun v hv hva => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact absurd rfl hva
          · by_cases hv_eq : v = vmin
            · exact hv_eq ▸ hlt
            · exact colexLt_trans hlt (hvmin v hvS hv_eq)
        · exact absurd hvmin_mem ha
        · refine ⟨vmin, Finset.mem_insert_of_mem hvmin_mem, fun v hv hvv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact hgt
          · exact hvmin v hvS hvv
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
        exact ⟨a, Finset.mem_singleton_self a, fun v hv hva => absurd (Finset.mem_singleton.mp hv) hva⟩
  · induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a S ha ih =>
      by_cases hSne : S.Nonempty
      · obtain ⟨vmax, hvmax_mem, hvmax⟩ := ih hSne
        rcases colexLt_trichotomy a vmax with hlt | rfl | hgt
        · refine ⟨vmax, Finset.mem_insert_of_mem hvmax_mem, fun v hv hvv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact hlt
          · exact hvmax v hvS hvv
        · exact absurd hvmax_mem ha
        · refine ⟨a, Finset.mem_insert_self a S, fun v hv hva => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact absurd rfl hva
          · by_cases hv_eq : v = vmax
            · exact hv_eq ▸ hgt
            · exact colexLt_trans (hvmax v hvS hv_eq) hgt
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
        exact ⟨a, Finset.mem_singleton_self a, fun v hv hva => absurd (Finset.mem_singleton.mp hv) hva⟩

/-- Draft 27 Lemma `le:three`:
let `A, D : Laurent (Index s)` be nonzero with every exposed vertex coefficient of `A` equal to `±1`.
If `D` is not `single v c * A` and `logMeasure A + ∫ arsinh(|D|/(4|A|)) < 0.325`,
then `D = (single v₁ s₁ + single v₂ s₂) * A` for distinct `v₁ ≠ v₂` and `|s₁| = |s₂| = 1`. -/
theorem lemma_three {s : ℕ} {A D : Manuscript.D23.Laurent (Manuscript.D23.Index s)}
    (hA : A ≠ 0) (hD : D ≠ 0)
    (hvert : ∀ (w : Fin s → ℝ) (v : Manuscript.D23.Index s),
      v ∈ A.coeff.support → (∀ u ∈ A.coeff.support, u ≠ v → dotW w v < dotW w u) → |A.coeff v| = 1)
    (hnot_mon : ¬ ∃ (c : ℤ) (v : Manuscript.D23.Index s), D = AddMonoidAlgebra.single v c * A)
    (hlt : Manuscript.D23.logMeasure A +
      ∫ x : Torus s, Real.arsinh (‖Manuscript.D23.torusEval D x‖ /
        (4 * ‖Manuscript.D23.torusEval A x‖)) < (325 : ℝ) / 1000) :
    ∃ (v₁ v₂ : Manuscript.D23.Index s) (s₁ s₂ : ℤ), v₁ ≠ v₂ ∧ |s₁| = 1 ∧ |s₂| = 1 ∧
      D = (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * A := by
  have hAsupp : A.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hA (AddMonoidAlgebra.ext h))
  have hDsupp : D.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hD (AddMonoidAlgebra.ext h))
  obtain ⟨⟨v_min, hv_min_mem, hv_min⟩, ⟨v_max, hv_max_mem, hv_max⟩⟩ := exists_colex_min_max hAsupp
  obtain ⟨⟨w_min, hw_min_mem, hw_min⟩, ⟨w_max, hw_max_mem, hw_max⟩⟩ := exists_colex_min_max hDsupp
  -- Step 1: pick `ε > 0` small enough that the regularized `(2/π) ∫_0^{π/2} (1/2) ∫ log(|A|^2 + τ|D|^2 + ε) < 0.325`.
  have hA_int := (Manuscript.D23.log_integrable hA).1
  have hA_ae := (Manuscript.D23.log_integrable hA).2
  let M_A : ℝ := ‖Manuscript.D23.torusEval A‖ ^ 2 + 1
  let M_D : ℝ := ‖Manuscript.D23.torusEval D‖ ^ 2 + 1
  have hM_A : 1 ≤ M_A := by dsimp only [M_A]; linarith [sq_nonneg ‖Manuscript.D23.torusEval A‖]
  have hM_D : 1 ≤ M_D := by dsimp only [M_D]; linarith [sq_nonneg ‖Manuscript.D23.torusEval D‖]
  let μθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (π / 2))
  let gε : ℝ → ℝ → ℝ := fun ε θ =>
    (1 / 2) * ∫ x : Torus s,
      Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
        (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2 + ε)
  let g0 : ℝ → ℝ := fun θ =>
    (1 / 2) * ∫ x : Torus s,
      Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
        (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval D x‖ ^ 2)
  have hdom_θ_int : Integrable (fun θ : ℝ =>
      |Manuscript.D23.logMeasure A| + (1 / 2) * |Real.log (M_A + 1)| +
        (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2))) μθ := by
    have hi := (intervalIntegrable_log_one_add_tau (a := M_D / (M_A + 1)) (by positivity)).const_mul (1 / 2 : ℝ)
    have h1 : IntervalIntegrable (fun θ : ℝ =>
        |Manuscript.D23.logMeasure A| + (1 / 2) * |Real.log (M_A + 1)| +
          (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2))) volume 0 (π / 2) :=
      (intervalIntegrable_const.add intervalIntegrable_const).add hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)).mp h1
  -- Show `gε (1/(k+1)) → g0` a.e. in `θ`, and dominated by `hdom_θ_int`, hence integral converges!
  have hgε_pt : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2),
      Tendsto (fun k : ℕ => gε (1 / ((k : ℝ) + 1)) θ) atTop (𝓝 (g0 θ)) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    set τ := 1 / (16 * Real.sin θ ^ 2)
    have hτ : 0 < τ := by positivity
    let bnd_x : Torus s → ℝ := fun x =>
      max (Real.log (M_A + τ * M_D + 1)) (-(2 * Real.log ‖Manuscript.D23.torusEval A x‖))
    have hbnd_x : Integrable bnd_x volume :=
      (integrable_const _).sup (hA_int.const_mul 2).neg
    have hint_lim := tendsto_integral_of_dominated_convergence bnd_x
      (F := fun k x => Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
        τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1)))
      (f := fun x => Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
        τ * ‖Manuscript.D23.torusEval D x‖ ^ 2))
      (fun k => (Continuous.log (by fun_prop) (fun x => by positivity)).aestronglyMeasurable)
      hbnd_x
      (fun k => by
        filter_upwards [hA_ae] with x hx
        have hposA : 0 < ‖Manuscript.D23.torusEval A x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
        have hlo : 2 * Real.log ‖Manuscript.D23.torusEval A x‖ ≤
            Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1)) := by
          have hnn : 0 ≤ τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1) := by positivity
          have h1 := Real.log_le_log (sq_pos_of_pos hposA)
            (show ‖Manuscript.D23.torusEval A x‖ ^ 2 ≤ ‖Manuscript.D23.torusEval A x‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1) by linarith)
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hhi : Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1)) ≤
            Real.log (M_A + τ * M_D + 1) := by
          apply Real.log_le_log (by positivity)
          have h1 := pow_le_pow_left₀ (norm_nonneg _) ((Manuscript.D23.torusEval A).norm_coe_le_norm x) 2
          have h2 := pow_le_pow_left₀ (norm_nonneg _) ((Manuscript.D23.torusEval D).norm_coe_le_norm x) 2
          have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          dsimp only [M_A, M_D]
          nlinarith [hτ]
        rw [Real.norm_eq_abs, abs_le]
        have hmr := le_max_right (Real.log (M_A + τ * M_D + 1)) (-(2 * Real.log ‖Manuscript.D23.torusEval A x‖))
        exact ⟨by linarith, hhi.trans (le_max_left _ _)⟩)
      (by
        filter_upwards [hA_ae] with x hx
        have hposA : 0 < ‖Manuscript.D23.torusEval A x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
        have hlim : Tendsto (fun k : ℕ => ‖Manuscript.D23.torusEval A x‖ ^ 2 +
            τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1))
            atTop (𝓝 (‖Manuscript.D23.torusEval A x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval D x‖ ^ 2)) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add
            (‖Manuscript.D23.torusEval A x‖ ^ 2 + τ * ‖Manuscript.D23.torusEval D x‖ ^ 2)
        exact (Real.continuousAt_log (by positivity)).tendsto.comp hlim)
    exact hint_lim.const_mul (1 / 2)
  have hgε_dom : ∀ k : ℕ, ∀ᵐ θ ∂μθ,
      ‖gε (1 / ((k : ℝ) + 1)) θ‖ ≤
        |Manuscript.D23.logMeasure A| + (1 / 2) * |Real.log (M_A + 1)| +
          (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := fun k => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hsin : 0 < Real.sin θ ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    set τ := 1 / (16 * Real.sin θ ^ 2)
    have hτ : 0 < τ := by positivity
    have hcont_x : Continuous (fun x : Torus s =>
        Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1))) :=
      Continuous.log (by fun_prop) (fun x => by positivity)
    have hint_x : Integrable (fun x : Torus s =>
        Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1))) volume :=
      hcont_x.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlo : Manuscript.D23.logMeasure A ≤ gε (1 / ((k : ℝ) + 1)) θ := by
      have h := integral_mono_ae (hA_int.const_mul 2) hint_x (by
        filter_upwards [hA_ae] with x hx
        have hposA : 0 < ‖Manuscript.D23.torusEval A x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
        have hnn : 0 ≤ τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1) := by positivity
        have h1 := Real.log_le_log (sq_pos_of_pos hposA)
          (show ‖Manuscript.D23.torusEval A x‖ ^ 2 ≤ ‖Manuscript.D23.torusEval A x‖ ^ 2 +
            τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + 1 / ((k : ℝ) + 1) by linarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at h1)
      rw [integral_const_mul] at h
      dsimp only [gε]
      change (∫ x : Torus s, Real.log ‖Manuscript.D23.torusEval A x‖) ≤ _
      linarith
    have hhi : gε (1 / ((k : ℝ) + 1)) θ ≤
        (1 / 2) * Real.log (M_A + 1) + (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
      have h := integral_mono hint_x (integrable_const (Real.log (M_A + 1 + τ * M_D))) (fun x => by
        apply Real.log_le_log (by positivity)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) ((Manuscript.D23.torusEval A).norm_coe_le_norm x) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) ((Manuscript.D23.torusEval D).norm_coe_le_norm x) 2
        have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        dsimp only [M_A, M_D]
        nlinarith [hτ])
      rw [integral_const, probReal_univ, one_smul] at h
      have heq : M_A + 1 + τ * M_D = (M_A + 1) * (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
        dsimp only [τ]; field_simp [(by linarith : (0 : ℝ) < M_A + 1).ne', hsin.ne']
      rw [heq, Real.log_mul (by linarith) (by positivity)] at h
      dsimp only [gε]; linarith
    have hlog_nn : 0 ≤ Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Manuscript.D23.logMeasure A), abs_nonneg (Real.log (M_A + 1))],
      by linarith [le_abs_self (Real.log (M_A + 1)), abs_nonneg (Manuscript.D23.logMeasure A)]⟩
  have hgε_meas : ∀ k : ℕ, AEStronglyMeasurable (gε (1 / ((k : ℝ) + 1))) μθ := fun k =>
    aestronglyMeasurable_integral_log_quad (Manuscript.D23.torusEval A).continuous
      (Manuscript.D23.torusEval D).continuous (1 / ((k : ℝ) + 1)) μθ
  have hlim_eps := (tendsto_integral_of_dominated_convergence _ hgε_meas hdom_θ_int hgε_dom (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hgε_pt θ hθ)).const_mul (2 / π)
  have hg0_eq : (2 / π) * ∫ θ, g0 θ ∂μθ =
      Manuscript.D23.logMeasure A +
        ∫ x : Torus s, Real.arsinh (‖Manuscript.D23.torusEval D x‖ /
          (4 * ‖Manuscript.D23.torusEval A x‖)) := by
    rw [fubini_arsinh_eq_avg_log hA]
    congr 1
    exact (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)).symm
  rw [hg0_eq] at hlim_eps
  obtain ⟨k₀, hk₀⟩ := (hlim_eps.eventually (gt_mem_nhds hlt)).exists
  set ε : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  -- Step 2: via `weyl_equidist` + DCT, for all large `n`, the 1D regularized integral along `kroneckerHom s n` is `< 0.325`.
  let gn : ℕ → ℝ → ℝ := fun n θ =>
    (1 / 2) * ∫ t : UnitAddCircle,
      Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 +
        (1 / (16 * Real.sin θ ^ 2)) *
          ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 + ε)
  have hgn_pt : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2),
      Tendsto (fun n => gn n θ) atTop (𝓝 (gε ε θ)) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    set τ := 1 / (16 * Real.sin θ ^ 2)
    have hτ : 0 < τ := by positivity
    let F_θ : Manuscript.D23.Trig s :=
      ⟨fun x => (Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
        τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + ε) : ℂ),
        Complex.continuous_ofReal.comp (Continuous.log (by fun_prop) (fun x => by positivity))⟩
    have hweyl := Manuscript.D26.weyl_equidist (kronecker_avoids s) F_θ
    have hre := (Complex.continuous_re.tendsto _).comp hweyl
    have hL : ∀ n, (∫ t : UnitAddCircle, F_θ (Manuscript.D26.dualMap (kroneckerHom s n) t)).re =
        ∫ t : UnitAddCircle, Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 + ε) := fun n => by
      have hi : Integrable (fun t : UnitAddCircle => F_θ (Manuscript.D26.dualMap (kroneckerHom s n) t)) volume :=
        (F_θ.continuous.comp (Manuscript.D26.dualMap_cont _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hc := Complex.reCLM.integral_comp_comm hi
      simpa [F_θ, Complex.reCLM_apply] using hc.symm
    have hR : (∫ x : Torus s, F_θ x).re =
        ∫ x : Torus s, Real.log (‖Manuscript.D23.torusEval A x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval D x‖ ^ 2 + ε) := by
      have hc := Complex.reCLM.integral_comp_comm (Manuscript.D23.integrable_trig F_θ)
      simpa [F_θ, Complex.reCLM_apply] using hc.symm
    change Tendsto (fun n => (∫ t : UnitAddCircle, F_θ (Manuscript.D26.dualMap (kroneckerHom s n) t)).re)
      atTop (𝓝 (∫ x : Torus s, F_θ x).re) at hre
    simp_rw [hL] at hre
    rw [hR] at hre
    exact hre.const_mul (1 / 2)
  have hdom_gn_int : Integrable (fun θ : ℝ =>
      (1 / 2) * |Real.log ε| + (1 / 2) * |Real.log (M_A + 1)| +
        (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2))) μθ := by
    have hi := (intervalIntegrable_log_one_add_tau (a := M_D / (M_A + 1)) (by positivity)).const_mul (1 / 2 : ℝ)
    have h1 : IntervalIntegrable (fun θ : ℝ =>
        (1 / 2) * |Real.log ε| + (1 / 2) * |Real.log (M_A + 1)| +
          (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2))) volume 0 (π / 2) :=
      (intervalIntegrable_const.add intervalIntegrable_const).add hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)).mp h1
  have hgn_meas : ∀ n : ℕ, AEStronglyMeasurable (gn n) μθ := fun n =>
    aestronglyMeasurable_integral_log_quad
      ((Manuscript.D23.torusEval A).continuous.comp (Manuscript.D26.dualMap_cont _))
      ((Manuscript.D23.torusEval D).continuous.comp (Manuscript.D26.dualMap_cont _)) ε μθ
  have hgn_dom : ∀ n : ℕ, ∀ᵐ θ ∂μθ,
      ‖gn n θ‖ ≤ (1 / 2) * |Real.log ε| + (1 / 2) * |Real.log (M_A + 1)| +
        (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := fun n => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hsin : 0 < Real.sin θ ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
    set τ := 1 / (16 * Real.sin θ ^ 2)
    have hτ : 0 < τ := by positivity
    have hcont_t : Continuous (fun t : UnitAddCircle =>
        Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 + ε)) :=
      Continuous.log ((((Manuscript.D23.torusEval A).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.pow 2).add
        (continuous_const.mul (((Manuscript.D23.torusEval D).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.pow 2)) |>.add
        continuous_const) (fun t => by positivity)
    have hint_t : Integrable (fun t : UnitAddCircle =>
        Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 + ε)) volume :=
      hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlo : (1 / 2) * Real.log ε ≤ gn n θ := by
      have h := integral_mono (integrable_const (Real.log ε)) hint_t (fun t =>
        Real.log_le_log hε_pos (by
          have : 0 ≤ ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap (kroneckerHom s n) t)‖ ^ 2 := by positivity
          linarith))
      rw [integral_const, probReal_univ, one_smul] at h
      dsimp only [gn]; linarith
    have hhi : gn n θ ≤ (1 / 2) * Real.log (M_A + 1) +
        (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
      have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h := integral_mono hint_t (integrable_const (Real.log (M_A + 1 + τ * M_D))) (fun t => by
        apply Real.log_le_log (by positivity)
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          ((Manuscript.D23.torusEval A).norm_coe_le_norm (Manuscript.D26.dualMap (kroneckerHom s n) t)) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _)
          ((Manuscript.D23.torusEval D).norm_coe_le_norm (Manuscript.D26.dualMap (kroneckerHom s n) t)) 2
        dsimp only [M_A, M_D]
        nlinarith [hτ])
      rw [integral_const, probReal_univ, one_smul] at h
      have heq : M_A + 1 + τ * M_D = (M_A + 1) * (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
        dsimp only [τ]; field_simp [(by linarith : (0 : ℝ) < M_A + 1).ne', hsin.ne']
      rw [heq, Real.log_mul (by linarith) (by positivity)] at h
      dsimp only [gn]; linarith
    have hlog_nn : 0 ≤ Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log (M_A + 1))],
      by linarith [le_abs_self (Real.log (M_A + 1)), abs_nonneg (Real.log ε)]⟩
  have hgn_lim := (tendsto_integral_of_dominated_convergence _ hgn_meas hdom_gn_int hgn_dom (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hgn_pt θ hθ)).const_mul (2 / π)
  have hev_lt : ∀ᶠ n in atTop, (2 / π) * ∫ θ, gn n θ ∂μθ < (325 : ℝ) / 1000 :=
    hgn_lim.eventually (gt_mem_nhds hk₀)
  -- Step 3: choose `n` large enough that `kroneckerHom s n` preserves colex order on all relevant finite supports.
  set v₁ := w_min - v_min
  set v₂ := w_max - v_max
  let U_fin : Finset (Manuscript.D23.Index s) :=
    A.coeff.support ∪ D.coeff.support ∪
      (A.coeff.support.image (fun u => v₁ + u)) ∪
      (A.coeff.support.image (fun u => v₂ + u))
  have hev_ord : ∀ᶠ n in atTop,
      ∀ u ∈ U_fin, ∀ v ∈ U_fin, colexLt u v → kroneckerHom s n u < kroneckerHom s n v := by
    rw [Filter.eventually_all_finset]
    intro u _
    rw [Filter.eventually_all_finset]
    intro v _
    by_cases h : colexLt u v
    · filter_upwards [kronecker_lt_of_colexLt h] with n hn _
      exact hn
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨n, hn_lt, hn_ord⟩ := (hev_lt.and hev_ord).exists
  set ψ := kroneckerHom s n
  have hψ_inj : Set.InjOn ψ (U_fin : Set (Manuscript.D23.Index s)) := by
    intro u hu v hv heq
    rcases colexLt_trichotomy u v with h1 | h2 | h3
    · exact absurd heq (ne_of_lt (hn_ord u hu v hv h1))
    · exact h2
    · exact absurd heq.symm (ne_of_lt (hn_ord v hv u hu h3))
  have hA_sub : A.coeff.support ⊆ U_fin := by
    intro u hu; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu))
  have hD_sub : D.coeff.support ⊆ U_fin := by
    intro u hu; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
  -- Vertex coefficient of `A` at `v_min` is `±1`.
  have hAmin_abs : |A.coeff v_min| = 1 := by
    refine hvert (fun i => ((n : ℝ) ^ (i : ℕ))) v_min hv_min_mem ?_
    intro u hu hune
    have hlt_u : ψ v_min < ψ u := hn_ord v_min (hA_sub hv_min_mem) u (hA_sub hu) (hv_min u hu hune)
    have hdot : ∀ x : Manuscript.D23.Index s, dotW (fun i => ((n : ℝ) ^ (i : ℕ))) x = (ψ x : ℝ) := fun x => by
      dsimp only [dotW, ψ, kroneckerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hdot]
    exact_mod_cast hlt_u
  -- Build shifted 1D polynomials `A₁, D₁ : ℤ[X]` from `mapDomain ψ A` and `mapDomain ψ D`.
  let A₁ : ℤ[X] := ∑ u ∈ A.coeff.support,
    Polynomial.C (A.coeff u) * Polynomial.X ^ (ψ u - ψ v_min).toNat
  let D₁ : ℤ[X] := ∑ u ∈ D.coeff.support,
    Polynomial.C (D.coeff u) * Polynomial.X ^ (ψ u - ψ w_min).toNat
  have hA_ge : ∀ u ∈ A.coeff.support, ψ v_min ≤ ψ u := fun u hu => by
    by_cases h : u = v_min
    · rw [h]
    · exact (hn_ord v_min (hA_sub hv_min_mem) u (hA_sub hu) (hv_min u hu h)).le
  have hD_ge : ∀ u ∈ D.coeff.support, ψ w_min ≤ ψ u := fun u hu => by
    by_cases h : u = w_min
    · rw [h]
    · exact (hn_ord w_min (hD_sub hw_min_mem) u (hD_sub hu) (hw_min u hu h)).le
  have hC_single : ∀ c : ℤ, (LaurentPolynomial.C c : LaurentPolynomial ℤ) = AddMonoidAlgebra.single 0 c :=
    fun _ => rfl
  have hA₁_toLaurent : Polynomial.toLaurent A₁ * LaurentPolynomial.T (ψ v_min) =
      AddMonoidAlgebra.mapDomain ψ A := by
    change Polynomial.toLaurent A₁ * LaurentPolynomial.T (ψ v_min) = AddMonoidAlgebra.mapDomainRingHom ℤ ψ A
    dsimp only [A₁]
    rw [map_sum, Finset.sum_mul]
    conv_rhs => rw [laurent_eq_sum_single A, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    change Polynomial.toLaurent (Polynomial.C (A.coeff u) * Polynomial.X ^ (ψ u - ψ v_min).toNat) *
        LaurentPolynomial.T (ψ v_min) = AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single u (A.coeff u))
    rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
      hC_single, LaurentPolynomial.T, LaurentPolynomial.T,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one, mul_one, AddMonoidAlgebra.mapDomain_single]
    congr 1
    have hnn : 0 ≤ ψ u - ψ v_min := sub_nonneg.mpr (hA_ge u hu)
    rw [Int.toNat_of_nonneg hnn]
    ring
  have hD₁_toLaurent : Polynomial.toLaurent D₁ * LaurentPolynomial.T (ψ w_min) =
      AddMonoidAlgebra.mapDomain ψ D := by
    change Polynomial.toLaurent D₁ * LaurentPolynomial.T (ψ w_min) = AddMonoidAlgebra.mapDomainRingHom ℤ ψ D
    dsimp only [D₁]
    rw [map_sum, Finset.sum_mul]
    conv_rhs => rw [laurent_eq_sum_single D, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    change Polynomial.toLaurent (Polynomial.C (D.coeff u) * Polynomial.X ^ (ψ u - ψ w_min).toNat) *
        LaurentPolynomial.T (ψ w_min) = AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single u (D.coeff u))
    rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
      hC_single, LaurentPolynomial.T, LaurentPolynomial.T,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one, mul_one, AddMonoidAlgebra.mapDomain_single]
    congr 1
    have hnn : 0 ≤ ψ u - ψ w_min := sub_nonneg.mpr (hD_ge u hu)
    rw [Int.toNat_of_nonneg hnn]
    ring
  have hA₁_coeff : ∀ u ∈ A.coeff.support, A₁.coeff (ψ u - ψ v_min).toNat = A.coeff u := fun u hu => by
    dsimp only [A₁]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single u]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro b hb hbu
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      intro heq
      have h1 : ψ b - ψ v_min = ψ u - ψ v_min := by
        have hb0 := Int.toNat_of_nonneg (sub_nonneg.mpr (hA_ge b hb))
        have hu0 := Int.toNat_of_nonneg (sub_nonneg.mpr (hA_ge u hu))
        omega
      exact hbu (hψ_inj (hA_sub hb) (hA_sub hu) (by omega))
    · intro h; exact absurd hu h
  have hD₁_coeff : ∀ u ∈ D.coeff.support, D₁.coeff (ψ u - ψ w_min).toNat = D.coeff u := fun u hu => by
    dsimp only [D₁]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single u]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro b hb hbu
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      intro heq
      have h1 : ψ b - ψ w_min = ψ u - ψ w_min := by
        have hb0 := Int.toNat_of_nonneg (sub_nonneg.mpr (hD_ge b hb))
        have hu0 := Int.toNat_of_nonneg (sub_nonneg.mpr (hD_ge u hu))
        omega
      exact hbu (hψ_inj (hD_sub hb) (hD_sub hu) (by omega))
    · intro h; exact absurd hu h
  have hA₁_c0 : |A₁.coeff 0| = 1 := by
    have h0 := hA₁_coeff v_min hv_min_mem
    simp only [sub_self, Int.toNat_zero] at h0
    rw [h0]; exact hAmin_abs
  have hD₁_c0 : D₁.coeff 0 ≠ 0 := by
    have h0 := hD₁_coeff w_min hw_min_mem
    simp only [sub_self, Int.toNat_zero] at h0
    rw [h0]; exact Finsupp.mem_support_iff.mp hw_min_mem
  -- Normalize sign of `A₁` so `P₁.coeff 0 = 1`.
  set sA : ℤ := A₁.coeff 0
  have hsA_sq : sA * sA = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hA₁_c0 with h | h <;> simp [sA, h]
  set P₁ : ℤ[X] := Polynomial.C sA * A₁
  have hP₁_c0 : P₁.coeff 0 = 1 := by dsimp only [P₁]; rw [Polynomial.coeff_C_mul]; exact hsA_sq
  -- Check `D₁` is not `C c * P₁`.
  have hD₁_not_mon : ¬ ∃ c : ℤ, D₁ = Polynomial.C c * P₁ := by
    rintro ⟨c, hc⟩
    apply hnot_mon
    refine ⟨c * sA, v₁, ?_⟩
    have hD₁_eq : D₁ = Polynomial.C (c * sA) * A₁ := by
      rw [hc]; dsimp only [P₁]; rw [Polynomial.C_mul, mul_assoc]
    have hmap_eq : AddMonoidAlgebra.mapDomain ψ D =
        AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single v₁ (c * sA) * A) := by
      rw [← hD₁_toLaurent, hD₁_eq, map_mul, Polynomial.toLaurent_C,
        hC_single, mul_assoc]
      have hshift : (LaurentPolynomial.T (ψ w_min) : LaurentPolynomial ℤ) =
          LaurentPolynomial.T (ψ v_min) * LaurentPolynomial.T (ψ v₁) := by
        rw [← LaurentPolynomial.T_add]
        congr 1; dsimp only [v₁]; rw [map_sub]; ring
      rw [hshift, ← mul_assoc (Polynomial.toLaurent A₁), hA₁_toLaurent,
        mul_comm _ (LaurentPolynomial.T (ψ v₁)), ← mul_assoc,
        LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        ← AddMonoidAlgebra.mapDomain_single]
      change AddMonoidAlgebra.mapDomainRingHom ℤ ψ (AddMonoidAlgebra.single v₁ (c * sA)) *
        AddMonoidAlgebra.mapDomainRingHom ℤ ψ A = AddMonoidAlgebra.mapDomainRingHom ℤ ψ _
      rw [← map_mul]
    ext u
    by_cases hu : u ∈ U_fin
    · have h1 := congrArg (fun R : LaurentPolynomial ℤ => R.coeff (ψ u)) hmap_eq
      have hsupp_rhs : (AddMonoidAlgebra.single v₁ (c * sA) * A).coeff.support ⊆ U_fin := by
        intro x hx
        have hne : (AddMonoidAlgebra.single v₁ (c * sA) * A).coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx
        rw [single_mul_coeff] at hne
        have hy : x - v₁ ∈ A.coeff.support := Finsupp.mem_support_iff.mpr fun h0 => by
          rw [h0, mul_zero] at hne; exact hne rfl
        have hxeq : x = v₁ + (x - v₁) := by abel
        rw [hxeq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      have hcoeff_map : ∀ (R : Manuscript.D23.Laurent (Manuscript.D23.Index s)),
          R.coeff.support ⊆ U_fin → (AddMonoidAlgebra.mapDomain ψ R).coeff (ψ u) = R.coeff u := by
        intro R hR
        change Finsupp.mapDomain ψ R.coeff (ψ u) = R.coeff u
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single u]
        · exact Finsupp.single_eq_same
        · intro y hy hyu
          exact Finsupp.single_eq_of_ne (fun heq => hyu (hψ_inj (hR hy) hu heq.symm))
        · intro hnot
          rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, zero_apply]
      rw [hcoeff_map D hD_sub, hcoeff_map _ hsupp_rhs] at h1
      exact h1
    · have hL : D.coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hu (hD_sub h)
      have hR : (AddMonoidAlgebra.single v₁ (c * sA) * A).coeff u = 0 := by
        rw [single_mul_coeff]
        by_contra hne
        have hmem : u - v₁ ∈ A.coeff.support := Finsupp.mem_support_iff.mpr fun h0 => by
          rw [h0, mul_zero] at hne; exact hne rfl
        have hu_in : u ∈ U_fin := by
          have : u = v₁ + (u - v₁) := by abel
          rw [this]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))
        exact hu hu_in
      rw [hL, hR]
  -- Check the 1D integral inequality for `(P₁, D₁)`.
  have heval1_toLaurent : ∀ (Q : ℤ[X]) (t : UnitAddCircle),
      Manuscript.D26.eval1 (Manuscript.D26.laurentToComplex (Polynomial.toLaurent Q)) t =
        (Q.map (Int.castRingHom ℂ)).eval (AddCircle.toCircle t : ℂ) := by
    intro Q t
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Polynomial.map_add, Polynomial.eval_add, ← hp, ← hq]
      unfold Manuscript.D26.eval1 Manuscript.D26.laurentToComplex
      change Finsupp.sum (((Polynomial.toLaurent p).coeff + (Polynomial.toLaurent q).coeff).mapRange
        (fun z : ℤ => (z : ℂ)) (by simp)) (fun m a => a * (AddCircle.fourier m t : ℂ)) = _
      rw [Finsupp.mapRange_add (by intros; push_cast; ring),
        Finsupp.sum_add_index' (by intros; simp) (by intros; ring)]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      unfold Manuscript.D26.eval1 Manuscript.D26.laurentToComplex
      rw [Finsupp.sum_mapRange_index (by simp)]
      have htoL : (LaurentPolynomial.C c * LaurentPolynomial.T (k : ℤ)).coeff = Finsupp.single (k : ℤ) c := by
        rw [hC_single, LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]; rfl
      change (LaurentPolynomial.C c * LaurentPolynomial.T (k : ℤ)).coeff.sum
        (fun m a => (a : ℂ) * (AddCircle.fourier m t : ℂ)) = _
      rw [htoL, Finsupp.sum_single_index (by simp)]
      simp only [eq_intCast, AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  have hnorm_P₁ : ∀ t : UnitAddCircle,
      ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) (fun _ => t)‖ =
        ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ := fun t => by
    have h1 : ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) (fun _ => t)‖ =
        ‖Manuscript.D23.torusEval (polyToLaurent1 A₁) (fun _ => t)‖ := by
      rw [torusEval_polyToLaurent1, torusEval_polyToLaurent1]
      dsimp only [P₁]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
      have : ‖(Int.castRingHom ℂ) sA‖ = 1 := by
        simp only [eq_intCast, Complex.norm_intCast]; exact_mod_cast hA₁_c0
      rw [this, one_mul]
    rw [h1, torusEval_polyToLaurent1, ← Manuscript.D26.eval1_spec1, Manuscript.D26.spec1,
      ← hA₁_toLaurent, Manuscript.D26.eval1_mul_T_norm, heval1_toLaurent]
  have hnorm_D₁ : ∀ t : UnitAddCircle,
      ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) (fun _ => t)‖ =
        ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ := fun t => by
    rw [torusEval_polyToLaurent1, ← Manuscript.D26.eval1_spec1, Manuscript.D26.spec1,
      ← hD₁_toLaurent, Manuscript.D26.eval1_mul_T_norm, heval1_toLaurent]
  have hP₁_ne : polyToLaurent1 P₁ ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Manuscript.D23.Laurent (Manuscript.D23.Index 1) => R.coeff (idx1 ((0 : ℕ) : ℤ))) h0
    rw [polyToLaurent1_coeff_nat P₁ 0, hP₁_c0] at hc
    exact one_ne_zero hc
  have hlt_1d : Manuscript.D23.logMeasure (polyToLaurent1 P₁) +
      ∫ x : Torus 1, Real.arsinh (‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ /
        (4 * ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖)) < (325 : ℝ) / 1000 := by
    rw [fubini_arsinh_eq_avg_log hP₁_ne, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
    refine lt_of_le_of_lt ?_ hn_lt
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Compare pointwise in `θ`: `Torus 1 ≃ UnitAddCircle` and `log(|A|^2 + τ|D|^2) ≤ log(|A|^2 + τ|D|^2 + ε)`.
    let e1 : UnitAddCircle ≃ᵐ Torus 1 := (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
    have hmp1 : MeasurePreserving e1 volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
    have hle_θ : ∀ᵐ θ ∂μθ,
        (1 / 2) * ∫ x : Torus 1,
          Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
            (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2) ≤
        gn n θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hsin : 0 < Real.sin θ ^ 2 :=
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
      set τ := 1 / (16 * Real.sin θ ^ 2)
      have hτ : 0 < τ := by positivity
      have hch := hmp1.integral_comp' (g := fun x : Torus 1 =>
        Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2))
      rw [← hch]
      change (1 / 2) * ∫ t : UnitAddCircle, Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) (fun _ => t)‖ ^ 2 +
          τ * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) (fun _ => t)‖ ^ 2) ≤ gn n θ
      simp_rw [hnorm_P₁, hnorm_D₁]
      dsimp only [gn]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hP₁_int := (Manuscript.D23.log_integrable hP₁_ne).1
      have hP₁_ae := (Manuscript.D23.log_integrable hP₁_ne).2
      have hA_ae_t : ∀ᵐ t : UnitAddCircle, ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ≠ 0 := by
        have h := hmp1.quasiMeasurePreserving.ae hP₁_ae
        filter_upwards [h] with t ht
        rwa [← hnorm_P₁ t]
      have hlog_int_t : Integrable (fun t : UnitAddCircle =>
          Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
            τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2)) volume := by
        have hP_int_t : Integrable (fun t : UnitAddCircle =>
            Real.log ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖) volume := by
          have := hmp1.integrable_comp_of_integrable hP₁_int
          refine this.congr (Eventually.of_forall fun t => ?_)
          change Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) (fun _ => t)‖ = _
          rw [hnorm_P₁ t]
        refine Integrable.mono' ((integrable_const (Real.log (M_A + τ * M_D))).sup (hP_int_t.const_mul 2).neg) ?_ ?_
        · exact (Measurable.log (Measurable.add
            (((Manuscript.D23.torusEval A).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.measurable.pow_const 2)
            (measurable_const.mul (((Manuscript.D23.torusEval D).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.measurable.pow_const 2)))).aestronglyMeasurable
        · filter_upwards [hA_ae_t] with t ht
          have hposA : 0 < ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ :=
            norm_pos_iff.mpr (norm_ne_zero_iff.mp ht)
          have hlo : 2 * Real.log ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ≤
              Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hposA)
              (le_add_of_nonneg_right (mul_nonneg hτ.le (sq_nonneg ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖)))
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hhi : Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2) ≤
              Real.log (M_A + τ * M_D) := by
            apply Real.log_le_log (by positivity)
            have h1 := pow_le_pow_left₀ (norm_nonneg _)
              ((Manuscript.D23.torusEval A).norm_coe_le_norm (Manuscript.D26.dualMap ψ t)) 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _)
              ((Manuscript.D23.torusEval D).norm_coe_le_norm (Manuscript.D26.dualMap ψ t)) 2
            dsimp only [M_A, M_D]
            nlinarith [hτ]
          rw [Real.norm_eq_abs, abs_le]
          change -(max (Real.log (M_A + τ * M_D)) (-(2 * Real.log ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖))) ≤ _ ∧
            _ ≤ max (Real.log (M_A + τ * M_D)) (-(2 * Real.log ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖))
          have hmr := le_max_right (Real.log (M_A + τ * M_D))
            (-(2 * Real.log ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖))
          exact ⟨by linarith, hhi.trans (le_max_left _ _)⟩
      have hcont_eps : Integrable (fun t : UnitAddCircle =>
          Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
            τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2 + ε)) volume := by
        have hcont : Continuous (fun t : UnitAddCircle =>
            Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2 + ε)) := by
          refine Continuous.log ?_ ?_
          · exact (((Manuscript.D23.torusEval A).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.pow 2).add
              (continuous_const.mul (((Manuscript.D23.torusEval D).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.pow 2)) |>.add
              continuous_const
          · intro t
            have h1 : 0 ≤ ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
              τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2 := by positivity
            linarith
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine integral_mono_ae hlog_int_t hcont_eps ?_
      filter_upwards [hA_ae_t] with t ht
      have hposA : 0 < ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ :=
        norm_pos_iff.mpr (norm_ne_zero_iff.mp ht)
      exact Real.log_le_log (by positivity) (by linarith)
    have hgn_int : Integrable (gn n) μθ :=
      Integrable.mono' hdom_gn_int (hgn_meas n) (hgn_dom n)
    -- Left side is integrable on `μθ` too.
    have hlhs_int : Integrable (fun θ => (1 / 2) * ∫ x : Torus 1,
        Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
          (1 / (16 * Real.sin θ ^ 2)) * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2)) μθ := by
      have hP₁_int := (Manuscript.D23.log_integrable hP₁_ne).1
      have hP₁_ae := (Manuscript.D23.log_integrable hP₁_ne).2
      have hdom_l : Integrable (fun θ : ℝ =>
          |Manuscript.D23.logMeasure (polyToLaurent1 P₁)| + (1 / 2) * |Real.log (M_A + 1)| +
            (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2))) μθ := by
        have hi := (intervalIntegrable_log_one_add_tau (a := M_D / (M_A + 1)) (by positivity)).const_mul (1 / 2 : ℝ)
        have h1 : IntervalIntegrable (fun θ : ℝ =>
            |Manuscript.D23.logMeasure (polyToLaurent1 P₁)| + (1 / 2) * |Real.log (M_A + 1)| +
              (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2))) volume 0 (π / 2) :=
          (intervalIntegrable_const.add intervalIntegrable_const).add hi
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)).mp h1
      refine Integrable.mono' hdom_l
        (aestronglyMeasurable_integral_log_quad0 (Manuscript.D23.torusEval (polyToLaurent1 P₁)).continuous
          (Manuscript.D23.torusEval (polyToLaurent1 D₁)).continuous μθ) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, hle_θ, hgn_dom n] with θ hθ hle hgn_b
        have hsin : 0 < Real.sin θ ^ 2 :=
          sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]))
        set τ := 1 / (16 * Real.sin θ ^ 2)
        have hτ : 0 < τ := by positivity
        have hlo : Manuscript.D23.logMeasure (polyToLaurent1 P₁) ≤
            (1 / 2) * ∫ x : Torus 1,
              Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2) := by
          have hlog_int_x : Integrable (fun x : Torus 1 =>
              Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2)) volume := by
            refine Integrable.mono' ((integrable_const (Real.log (M_A + τ * M_D))).sup (hP₁_int.const_mul 2).neg) ?_ ?_
            · exact (Measurable.log (Measurable.add
                ((Manuscript.D23.torusEval (polyToLaurent1 P₁)).continuous.norm.measurable.pow_const 2)
                (measurable_const.mul ((Manuscript.D23.torusEval (polyToLaurent1 D₁)).continuous.norm.measurable.pow_const 2)))).aestronglyMeasurable
            · filter_upwards [hP₁_ae] with x hx
              have hposP : 0 < ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ :=
                norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
              have h1 := Real.log_le_log (sq_pos_of_pos hposP)
                (le_add_of_nonneg_right (mul_nonneg hτ.le (sq_nonneg ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖)))
              rw [Real.log_pow, Nat.cast_ofNat] at h1
              have h2 : Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
                    τ * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2) ≤
                  Real.log (M_A + τ * M_D) := by
                have hx_eq : x = (fun _ : Fin 1 => x 0) := funext fun i => by rw [Subsingleton.elim i 0]
                rw [hx_eq, hnorm_P₁, hnorm_D₁]
                apply Real.log_le_log (by
                  have hposP' : 0 < ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ (x 0))‖ := by
                    rw [← hnorm_P₁, ← hx_eq]; exact hposP
                  positivity)
                have hA1 := pow_le_pow_left₀ (norm_nonneg _)
                  ((Manuscript.D23.torusEval A).norm_coe_le_norm (Manuscript.D26.dualMap ψ (x 0))) 2
                have hD1 := pow_le_pow_left₀ (norm_nonneg _)
                  ((Manuscript.D23.torusEval D).norm_coe_le_norm (Manuscript.D26.dualMap ψ (x 0))) 2
                dsimp only [M_A, M_D]
                nlinarith [hτ]
              rw [Real.norm_eq_abs, abs_le]
              change -(max (Real.log (M_A + τ * M_D)) (-(2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖))) ≤ _ ∧
                _ ≤ max (Real.log (M_A + τ * M_D)) (-(2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖))
              have hmr := le_max_right (Real.log (M_A + τ * M_D))
                (-(2 * Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖))
              exact ⟨by linarith, h2.trans (le_max_left _ _)⟩
          have h := integral_mono_ae (hP₁_int.const_mul 2) hlog_int_x (by
            filter_upwards [hP₁_ae] with x hx
            have hposP : 0 < ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ :=
              norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
            have h1 := Real.log_le_log (sq_pos_of_pos hposP)
              (le_add_of_nonneg_right (mul_nonneg hτ.le (sq_nonneg ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖)))
            rwa [Real.log_pow, Nat.cast_ofNat] at h1)
          rw [integral_const_mul] at h
          change (∫ x : Torus 1, Real.log ‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖) ≤ _
          linarith
        have hhi : (1 / 2) * ∫ x : Torus 1,
              Real.log (‖Manuscript.D23.torusEval (polyToLaurent1 P₁) x‖ ^ 2 +
                τ * ‖Manuscript.D23.torusEval (polyToLaurent1 D₁) x‖ ^ 2) ≤
            (1 / 2) * Real.log (M_A + 1) +
              (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
          have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          have hhi_gn : gn n θ ≤ (1 / 2) * Real.log (M_A + 1) +
              (1 / 2) * Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
            have hcont_t : Continuous (fun t : UnitAddCircle =>
                Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
                  τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2 + ε)) :=
              Continuous.log ((((Manuscript.D23.torusEval A).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.pow 2).add
                (continuous_const.mul (((Manuscript.D23.torusEval D).continuous.comp (Manuscript.D26.dualMap_cont _)).norm.pow 2)) |>.add
                continuous_const) (fun t => by
                  have h1 : 0 ≤ ‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
                    τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2 := by positivity
                  linarith)
            have hint_t : Integrable (fun t : UnitAddCircle =>
                Real.log (‖Manuscript.D23.torusEval A (Manuscript.D26.dualMap ψ t)‖ ^ 2 +
                  τ * ‖Manuscript.D23.torusEval D (Manuscript.D26.dualMap ψ t)‖ ^ 2 + ε)) volume :=
              hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have h := integral_mono hint_t (integrable_const (Real.log (M_A + 1 + τ * M_D))) (fun t => by
              apply Real.log_le_log (by positivity)
              have h1 := pow_le_pow_left₀ (norm_nonneg _)
                ((Manuscript.D23.torusEval A).norm_coe_le_norm (Manuscript.D26.dualMap ψ t)) 2
              have h2 := pow_le_pow_left₀ (norm_nonneg _)
                ((Manuscript.D23.torusEval D).norm_coe_le_norm (Manuscript.D26.dualMap ψ t)) 2
              dsimp only [M_A, M_D]
              nlinarith [hτ])
            rw [integral_const, probReal_univ, one_smul] at h
            have heq : M_A + 1 + τ * M_D = (M_A + 1) * (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) := by
              dsimp only [τ]; field_simp [(by linarith : (0 : ℝ) < M_A + 1).ne', hsin.ne']
            rw [heq, Real.log_mul (by linarith) (by positivity)] at h
            dsimp only [gn]; linarith
          exact hle.trans hhi_gn
        have hlog_nn : 0 ≤ Real.log (1 + (M_D / (M_A + 1)) / (16 * Real.sin θ ^ 2)) :=
          Real.log_nonneg (le_add_of_nonneg_right (by positivity))
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le (Manuscript.D23.logMeasure (polyToLaurent1 P₁)), abs_nonneg (Real.log (M_A + 1))],
          by linarith [le_abs_self (Real.log (M_A + 1)), abs_nonneg (Manuscript.D23.logMeasure (polyToLaurent1 P₁))]⟩
    exact integral_mono_ae hlhs_int hgn_int hle_θ
  -- Step 4: apply 1D `lemma_three_1d` and lift the binomial identity back to `Laurent (Index s)`.
  obtain ⟨a, t₁, t₂, ha_pos, ht₁_abs, ht₂_abs, hD₁_bin⟩ :=
    lemma_three_1d hP₁_c0 hD₁_c0 hD₁_not_mon hlt_1d
  set s₁ : ℤ := t₁ * sA
  set s₂ : ℤ := t₂ * sA
  have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; rw [abs_mul, ht₁_abs, hA₁_c0, one_mul]
  have hs₂_abs : |s₂| = 1 := by dsimp only [s₂]; rw [abs_mul, ht₂_abs, hA₁_c0, one_mul]
  have hD₁_A₁ : D₁ = (Polynomial.C s₁ + Polynomial.C s₂ * Polynomial.X ^ a) * A₁ := by
    rw [hD₁_bin]; dsimp only [P₁, s₁, s₂]
    rw [Polynomial.C_mul, Polynomial.C_mul]; ring
  -- Compute `natDegree A₁ = (ψ v_max - ψ v_min).toNat` and `natDegree D₁ = (ψ w_max - ψ w_min).toNat`.
  have hA₁_deg : A₁.natDegree = (ψ v_max - ψ v_min).toNat := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      dsimp only [A₁]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro u hu
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      have hle_max : ψ u ≤ ψ v_max := by
        by_cases h : u = v_max
        · rw [h]
        · exact (hn_ord u (hA_sub hu) v_max (hA_sub hv_max_mem) (hv_max u hu h)).le
      have h1 : (ψ u - ψ v_min).toNat ≤ (ψ v_max - ψ v_min).toNat :=
        Int.toNat_le_toNat (by omega)
      omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hA₁_coeff v_max hv_max_mem]
      exact Finsupp.mem_support_iff.mp hv_max_mem
  have hD₁_deg : D₁.natDegree = (ψ w_max - ψ w_min).toNat := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      dsimp only [D₁]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro u hu
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      have hle_max : ψ u ≤ ψ w_max := by
        by_cases h : u = w_max
        · rw [h]
        · exact (hn_ord u (hD_sub hu) w_max (hD_sub hw_max_mem) (hw_max u hu h)).le
      have h1 : (ψ u - ψ w_min).toNat ≤ (ψ w_max - ψ w_min).toNat :=
        Int.toNat_le_toNat (by omega)
      omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hD₁_coeff w_max hw_max_mem]
      exact Finsupp.mem_support_iff.mp hw_max_mem
  have hbin_deg : (Polynomial.C s₁ + Polynomial.C s₂ * Polynomial.X ^ a).natDegree = a := by
    have hs₂_ne : s₂ ≠ 0 := fun h => by rw [h, abs_zero] at hs₂_abs; norm_num at hs₂_abs
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul_X_pow a s₂ hs₂_ne]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow a s₂ hs₂_ne]; omega
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0; have := congrArg (fun p : ℤ[X] => p.coeff 0) h0
    rw [Polynomial.coeff_zero] at this
    have hsA0 : sA = 0 := this
    rw [hsA0, abs_zero] at hA₁_c0; norm_num at hA₁_c0
  have hbin_ne : Polynomial.C s₁ + Polynomial.C s₂ * Polynomial.X ^ a ≠ 0 := by
    intro h0; have := congrArg Polynomial.natDegree h0
    rw [hbin_deg, Polynomial.natDegree_zero] at this; omega
  have ha_eq : (a : ℤ) = ψ v₂ - ψ v₁ := by
    have hdeg_mul := congrArg Polynomial.natDegree hD₁_A₁
    rw [Polynomial.natDegree_mul hbin_ne hA₁_ne, hbin_deg, hA₁_deg, hD₁_deg] at hdeg_mul
    have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (hA_ge v_max hv_max_mem))
    have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (hD_ge w_max hw_max_mem))
    dsimp only [v₁, v₂]
    rw [map_sub, map_sub]
    omega
  have hv12_ne : v₁ ≠ v₂ := by
    intro heq; rw [heq, sub_self] at ha_eq; omega
  -- Lift `hD₁_A₁` back to `Laurent (Index s)`.
  let RHS : Manuscript.D23.Laurent (Manuscript.D23.Index s) :=
    (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * A
  have hmap_eq : AddMonoidAlgebra.mapDomain ψ D = AddMonoidAlgebra.mapDomain ψ RHS := by
    rw [← hD₁_toLaurent, hD₁_A₁, map_mul, mul_assoc]
    have hshift : (LaurentPolynomial.T (ψ w_min) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T (ψ v_min) * LaurentPolynomial.T (ψ v₁) := by
      rw [← LaurentPolynomial.T_add]; congr 1; dsimp only [v₁]; rw [map_sub]; ring
    rw [hshift, ← mul_assoc (Polynomial.toLaurent A₁), hA₁_toLaurent,
      mul_comm (AddMonoidAlgebra.mapDomain ψ A), ← mul_assoc]
    dsimp only [RHS]
    change _ = AddMonoidAlgebra.mapDomainRingHom ℤ ψ _
    rw [map_mul (AddMonoidAlgebra.mapDomainRingHom ℤ ψ)]
    change _ * AddMonoidAlgebra.mapDomain ψ A = _ * AddMonoidAlgebra.mapDomain ψ A
    congr 1
    change Polynomial.toLaurent (Polynomial.C s₁ + Polynomial.C s₂ * Polynomial.X ^ a) * LaurentPolynomial.T (ψ v₁) =
      AddMonoidAlgebra.mapDomainRingHom ℤ ψ (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂)
    rw [map_add (Polynomial.toLaurent : ℤ[X] →+* LaurentPolynomial ℤ),
      Polynomial.toLaurent_C,
      map_mul (Polynomial.toLaurent : ℤ[X] →+* LaurentPolynomial ℤ),
      Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
      hC_single, hC_single,
      LaurentPolynomial.T, LaurentPolynomial.T,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
      add_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one, mul_one,
      map_add (AddMonoidAlgebra.mapDomainRingHom ℤ ψ)]
    change AddMonoidAlgebra.single (ψ v₁) s₁ + AddMonoidAlgebra.single ((a : ℤ) + ψ v₁) s₂ =
      AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single v₁ s₁) +
      AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single v₂ s₂)
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
    congr 2
    omega
  have hRHS_sub : RHS.coeff.support ⊆ U_fin := by
    intro u hu
    dsimp only [RHS] at hu
    rw [add_mul] at hu
    have hmem_add := Finsupp.support_add hu
    rcases Finset.mem_union.mp hmem_add with h1 | h2
    · have hne : (AddMonoidAlgebra.single v₁ s₁ * A).coeff u ≠ 0 := Finsupp.mem_support_iff.mp h1
      rw [single_mul_coeff] at hne
      have hy : u - v₁ ∈ A.coeff.support := Finsupp.mem_support_iff.mpr fun h0 => by
        rw [h0, mul_zero] at hne; exact hne rfl
      have hueq : u = v₁ + (u - v₁) := by abel
      rw [hueq]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
    · have hne : (AddMonoidAlgebra.single v₂ s₂ * A).coeff u ≠ 0 := Finsupp.mem_support_iff.mp h2
      rw [single_mul_coeff] at hne
      have hy : u - v₂ ∈ A.coeff.support := Finsupp.mem_support_iff.mpr fun h0 => by
        rw [h0, mul_zero] at hne; exact hne rfl
      have hueq : u = v₂ + (u - v₂) := by abel
      rw [hueq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  refine ⟨v₁, v₂, s₁, s₂, hv12_ne, hs₁_abs, hs₂_abs, ?_⟩
  ext u
  by_cases hu : u ∈ U_fin
  · have h1 := congrArg (fun R : LaurentPolynomial ℤ => R.coeff (ψ u)) hmap_eq
    have hcoeff_map : ∀ (R : Manuscript.D23.Laurent (Manuscript.D23.Index s)),
        R.coeff.support ⊆ U_fin → (AddMonoidAlgebra.mapDomain ψ R).coeff (ψ u) = R.coeff u := by
      intro R hR
      change Finsupp.mapDomain ψ R.coeff (ψ u) = R.coeff u
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single u]
      · exact Finsupp.single_eq_same
      · intro y hy hyu
        exact Finsupp.single_eq_of_ne (fun heq => hyu (hψ_inj (hR hy) hu heq.symm))
      · intro hnot
        rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, zero_apply]
    rw [hcoeff_map D hD_sub, hcoeff_map RHS hRHS_sub] at h1
    exact h1
  · have hL : D.coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hu (hD_sub h)
    have hR : RHS.coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hu (hRHS_sub h)
    rw [hL, hR]

/-! ### 7. Application to `(F, G, j)`: Binomial Structure `eq:bin` and Slack Bound `eq:slack` -/

/-- Fiberwise Wiener bound for a matched pair `(F, G)` with `F_i = G_i` for `i < j`:
`‖D(y)‖ / ‖A(y)‖ ≤ 4 * sinh (m(y))`, hence `arsinh (‖D(y)‖ / (4 * ‖A(y)‖)) ≤ m(y)`. -/
lemma fiber_wiener_sinh_bound {m j : ℕ} (hj : 1 ≤ j)
    {F G : Manuscript.D23.Laurent (Manuscript.D23.Index (m + 1))}
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1), ‖Manuscript.D23.torusEval F x‖ = ‖Manuscript.D23.torusEval G x‖)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    (y : Torus m) (hyA : Manuscript.D23.torusEval (layer F 0) y ≠ 0) :
    let m_y := fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖
    0 ≤ m_y ∧
    ‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
      (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖) ≤ Real.sinh m_y ∧
    Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
      (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖)) ≤ m_y := by
  intro m_y
  set P := fiberPoly F y
  set Q := fiberPoly G y
  have hP0 : P.coeff 0 ≠ 0 := by
    dsimp only [P]; rw [fiberPoly_coeff hF_nn y 0]; exact hyA
  have hP_ne : P ≠ 0 := fun h => hP0 (by rw [h, Polynomial.coeff_zero])
  have hPQ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖P.eval z‖ :=
    fun z hz => (fiberPoly_eval_norm_eq hF_nn hG_nn hnorm_eq y hz).symm
  obtain ⟨f, g, hf_sum, hg_sum, hWf, hWg, hf0, hg0, hf_norm, hg_norm, _, _⟩ :=
    blaschke_pair hP_ne hPQ_norm
  set W := reflectPoly P
  have hM_pos : 0 < P.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hP_ne
  have hW0_ne : W.eval 0 ≠ 0 := reflectPoly_eval_zero_ne_zero hP_ne
  have hW_c0 : polySeq W 0 ≠ 0 := by simpa [polySeq, Polynomial.coeff_zero_eq_eval_zero] using hW0_ne
  have hPQ_lt : ∀ k < j, P.coeff k = Q.coeff k := fun k hk => by
    dsimp only [P, Q]
    rw [fiberPoly_coeff hF_nn y k, fiberPoly_coeff hG_nn y k, heq_lt k hk]
  have hlin : ∀ n, cprod (polySeq W) (fun k => f k - g k) n =
      W.eval 0 * (P.coeff n - Q.coeff n) := fun n => by
    unfold cprod
    have hsp : ∀ k ∈ Finset.range (n + 1),
        polySeq W k * (f (n - k) - g (n - k)) =
          polySeq W k * f (n - k) - polySeq W k * g (n - k) := fun k _ => by ring
    rw [Finset.sum_congr rfl hsp, Finset.sum_sub_distrib]
    change cprod (polySeq W) f n - cprod (polySeq W) g n = _
    rw [congrFun hWf n, congrFun hWg n]
    simp only [polySeq, Polynomial.coeff_C_mul]; ring
  have hfg_lt : ∀ k < j, f k - g k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkj
      have hck := hlin k
      rw [hPQ_lt k hkj, sub_self, mul_zero] at hck
      unfold cprod at hck
      rw [Finset.sum_eq_single 0] at hck
      · simp only [Nat.sub_zero] at hck
        exact (mul_eq_zero.mp hck).resolve_left hW_c0
      · intro r hr hr0
        have hlt : k - r < k := by rw [Finset.mem_range] at hr; omega
        dsimp only
        rw [ih (k - r) hlt (lt_trans hlt hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
  have hfj_eq : f j - g j = P.coeff j - Q.coeff j := by
    have hcj := hlin j
    unfold cprod at hcj
    rw [Finset.sum_eq_single 0] at hcj
    · simp only [Nat.sub_zero] at hcj
      have hW0' : polySeq W 0 = W.eval 0 := by simp [polySeq, Polynomial.coeff_zero_eq_eval_zero]
      rw [hW0'] at hcj
      exact mul_left_cancel₀ hW0_ne hcj
    · intro r hr hr0
      have hlt : j - r < j := by rw [Finset.mem_range] at hr; omega
      dsimp only
      rw [hfg_lt (j - r) hlt, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
  have hf_j := wiener_coeff_bound hf_sum hM_pos (fun z hz => (hf_norm z hz).le) hj
  have hg_j := wiener_coeff_bound hg_sum hM_pos (fun z hz => (hg_norm z hz).le) hj
  rw [hf0, ← Polynomial.coeff_zero_eq_eval_zero] at hf_j
  rw [hg0, ← Polynomial.coeff_zero_eq_eval_zero, ← hPQ_lt 0 (by omega)] at hg_j
  have hA_pos : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr hP0
  have hM_ge : ‖P.coeff 0‖ ≤ P.mahlerMeasure := by
    have h0 : 0 ≤ ‖f j‖ := norm_nonneg _
    have h1 : ‖P.coeff 0‖ ^ 2 / P.mahlerMeasure ≤ P.mahlerMeasure := by linarith
    rw [div_le_iff₀ hM_pos] at h1
    nlinarith [sq_nonneg (‖P.coeff 0‖ - P.mahlerMeasure)]
  have hA_eq : ‖Manuscript.D23.torusEval (layer F 0) y‖ = ‖P.coeff 0‖ := by
    dsimp only [P]; rw [fiberPoly_coeff hF_nn y 0]
  have hD_eq : ‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ = ‖P.coeff j - Q.coeff j‖ := by
    dsimp only [P, Q]
    rw [fiberPoly_coeff hF_nn y j, fiberPoly_coeff hG_nn y j]
    have hsub : Manuscript.D23.torusEval (layer F j - layer G j) y =
        Manuscript.D23.torusEval (layer F j) y - Manuscript.D23.torusEval (layer G j) y := by
      rw [← Manuscript.D23.evalHom_apply, ← Manuscript.D23.evalHom_apply, ← Manuscript.D23.evalHom_apply, map_sub]
    rw [hsub]
  have hm_eq : m_y = Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖ := by
    dsimp only [m_y, fiberLog, P]; rw [hA_eq]
  have hm_nn : 0 ≤ m_y := by
    rw [hm_eq]; linarith [Real.log_le_log hA_pos hM_ge]
  have hexp_m : Real.exp m_y = P.mahlerMeasure / ‖P.coeff 0‖ := by
    rw [hm_eq, Real.exp_sub, Real.exp_log hM_pos, Real.exp_log hA_pos]
  have hexp_neg_m : Real.exp (-m_y) = ‖P.coeff 0‖ / P.mahlerMeasure := by
    rw [Real.exp_neg, hexp_m, inv_div]
  have hsinh : Real.sinh m_y = (P.mahlerMeasure - ‖P.coeff 0‖ ^ 2 / P.mahlerMeasure) / (2 * ‖P.coeff 0‖) := by
    rw [Real.sinh_eq, hexp_m, hexp_neg_m]
    field_simp [hA_pos.ne', hM_pos.ne']
  have hD_le : ‖P.coeff j - Q.coeff j‖ ≤ 2 * (P.mahlerMeasure - ‖P.coeff 0‖ ^ 2 / P.mahlerMeasure) := by
    rw [← hfj_eq]
    calc ‖f j - g j‖ ≤ ‖f j‖ + ‖g j‖ := norm_sub_le _ _
      _ ≤ 2 * (P.mahlerMeasure - ‖P.coeff 0‖ ^ 2 / P.mahlerMeasure) := by linarith
  have hdiv_le : ‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
      (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖) ≤ Real.sinh m_y := by
    rw [hA_eq, hD_eq, hsinh, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have harsinh_le : Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
      (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖)) ≤ m_y := by
    calc Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
            (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖))
        ≤ Real.arsinh (Real.sinh m_y) := Real.arsinh_le_arsinh.mpr hdiv_le
      _ = m_y := Real.arsinh_sinh m_y
  exact ⟨hm_nn, hdiv_le, harsinh_le⟩

/-- Combined first-layer structure (`eq:bin` and `eq:slack`):
given `(F, G, j)` from `good_matched_direction`, `D = layer F j - layer G j` equals
`(single v₁ s₁ + single v₂ s₂) * layer F 0` for distinct `v₁ ≠ v₂` and `|s₁| = |s₂| = 1`,
and the slack `logMeasure (layer F 0) + Δ < 13 / 1000`. -/
theorem first_layer_binomial {m j : ℕ} (hj : 1 ≤ j)
    {F G : Manuscript.D23.Laurent (Manuscript.D23.Index (m + 1))}
    (hF0 : F ≠ 0)
    (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1), ‖Manuscript.D23.torusEval F x‖ = ‖Manuscript.D23.torusEval G x‖)
    (hlog : Manuscript.D23.logMeasure F ≤ Real.log rho)
    (hA0 : layer F 0 ≠ 0)
    (heq_lt : ∀ i < j, layer F i = layer G i)
    (hD_ne : layer F j ≠ layer G j)
    (hnot_mon : ¬ ∃ (c : ℤ) (v : Manuscript.D23.Index m),
      layer F j - layer G j = AddMonoidAlgebra.single v c * layer F 0) :
    ∃ (v₁ v₂ : Manuscript.D23.Index m) (s₁ s₂ : ℤ),
      v₁ ≠ v₂ ∧ |s₁| = 1 ∧ |s₂| = 1 ∧
      layer F j - layer G j = (AddMonoidAlgebra.single v₁ s₁ + AddMonoidAlgebra.single v₂ s₂) * layer F 0 ∧
      Integrable (fun y : Torus m =>
        (fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖) -
          Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
            (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖))) volume ∧
      (∀ᵐ y : Torus m, 0 ≤ (fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖) -
          Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
            (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖))) ∧
      Manuscript.D23.logMeasure (layer F 0) +
        (∫ y : Torus m, ((fiberLog F y - Real.log ‖Manuscript.D23.torusEval (layer F 0) y‖) -
          Real.arsinh (‖Manuscript.D23.torusEval (layer F j - layer G j) y‖ /
            (4 * ‖Manuscript.D23.torusEval (layer F 0) y‖)))) < (13 : ℝ) / 1000 := by
  set A := layer F 0
  set D := layer F j - layer G j
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hD_ne
  obtain ⟨hℓ_int, hF_fub⟩ := logMeasure_eq_integral_fiberLog hF0 hF_nn
  have hA_int := (Manuscript.D23.log_integrable hA0).1
  have hA_ae := (Manuscript.D23.log_integrable hA0).2
  let mfn : Torus m → ℝ := fun y => fiberLog F y - Real.log ‖Manuscript.D23.torusEval A y‖
  let xfn : Torus m → ℝ := fun y =>
    Real.arsinh (‖Manuscript.D23.torusEval D y‖ / (4 * ‖Manuscript.D23.torusEval A y‖))
  have hmfn_int : Integrable mfn volume := hℓ_int.sub hA_int
  have hpt : ∀ᵐ y : Torus m, 0 ≤ mfn y ∧ 0 ≤ xfn y ∧ xfn y ≤ mfn y := by
    filter_upwards [hA_ae] with y hyA
    have hyA' : Manuscript.D23.torusEval A y ≠ 0 := norm_ne_zero_iff.mp hyA
    obtain ⟨hm_nn, _, hx_le⟩ := fiber_wiener_sinh_bound hj hF_nn hG_nn hnorm_eq heq_lt y hyA'
    have hx_nn : 0 ≤ xfn y := by
      dsimp only [xfn]; rw [Real.arsinh_nonneg_iff]; positivity
    exact ⟨hm_nn, hx_nn, hx_le⟩
  have hxfn_int : Integrable xfn volume := by
    refine Integrable.mono' hmfn_int ?_ ?_
    · have hm : Measurable xfn :=
        Real.continuous_arsinh.measurable.comp
          ((Manuscript.D23.torusEval D).continuous.norm.measurable.div
            (measurable_const.mul (Manuscript.D23.torusEval A).continuous.norm.measurable))
      exact hm.aestronglyMeasurable
    · filter_upwards [hpt] with y ⟨_, hx_nn, hx_le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hx_nn]; exact hx_le
  have hcost : Manuscript.D23.logMeasure A + (∫ y : Torus m, xfn y) ≤ Manuscript.D23.logMeasure F := by
    have h1 := integral_mono_ae hxfn_int hmfn_int (hpt.mono fun _ h => h.2.2)
    have hm_int_eq : (∫ y : Torus m, mfn y) = Manuscript.D23.logMeasure F - Manuscript.D23.logMeasure A := by
      dsimp only [mfn]
      rw [integral_sub hℓ_int hA_int, ← hF_fub]; rfl
    linarith
  have hA_le_F : Manuscript.D23.logMeasure A ≤ Manuscript.D23.logMeasure F := by
    have hx_int_nn : 0 ≤ ∫ y : Torus m, xfn y := integral_nonneg_of_ae (hpt.mono fun _ h => h.2.1)
    linarith
  have hA_lt_log2 : Manuscript.D23.logMeasure A < Real.log 2 := by
    have hlog2 : (32309 : ℝ) / 100000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [log_rho_lt]
  have hvert_A : ∀ (w : Fin m → ℝ) (v : Manuscript.D23.Index m),
      v ∈ A.coeff.support → (∀ u ∈ A.coeff.support, u ≠ v → dotW w v < dotW w u) → |A.coeff v| = 1 :=
    fun _w _v hv hstrict => by
      rcases vertex_coeff_pm_one hA0 hA_lt_log2 hv hstrict with h | h <;> simp [h]
  have hlt_325 : Manuscript.D23.logMeasure A + (∫ y : Torus m, xfn y) < (325 : ℝ) / 1000 := by
    linarith [log_rho_lt]
  obtain ⟨v₁, v₂, s₁, s₂, hv12, hs₁, hs₂, hD_eq⟩ :=
    lemma_three hA0 hD0 hvert_A hnot_mon hlt_325
  -- Evaluate `∫ y, xfn y = ∫ t : UnitAddCircle, arsinh(|1 + toCircle t| / 4)`.
  have hxfn_eq : (∫ y : Torus m, xfn y) =
      ∫ t : UnitAddCircle, Real.arsinh (‖(1 : ℂ) + (AddCircle.toCircle t : ℂ)‖ / 4) := by
    set c : ℂ := ((s₁ * s₂ : ℤ) : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]; rw [Complex.norm_intCast]; push_cast; rw [abs_mul]
      have h1 : |(s₁ : ℝ)| = 1 := by exact_mod_cast hs₁
      have h2 : |(s₂ : ℝ)| = 1 := by exact_mod_cast hs₂
      rw [h1, h2, mul_one]
    have hxfn_ae : ∀ᵐ y : Torus m,
        xfn y = Real.arsinh (‖(1 : ℂ) + c * Manuscript.D23.charF (v₂ - v₁) y‖ / 4) := by
      filter_upwards [hA_ae] with y hyA
      dsimp only [xfn]
      congr 1
      have hD_eval : Manuscript.D23.torusEval D y =
          ((s₁ : ℂ) * Manuscript.D23.charF v₁ y + (s₂ : ℂ) * Manuscript.D23.charF v₂ y) *
            Manuscript.D23.torusEval A y := by
        rw [hD_eq, ← Manuscript.D23.evalHom_apply, map_mul, map_add,
          Manuscript.D23.evalHom_apply, Manuscript.D23.evalHom_apply, Manuscript.D23.evalHom_apply,
          torusEval_single, torusEval_single]
      have hnorm_fac : ‖(s₁ : ℂ) * Manuscript.D23.charF v₁ y + (s₂ : ℂ) * Manuscript.D23.charF v₂ y‖ =
          ‖(1 : ℂ) + c * Manuscript.D23.charF (v₂ - v₁) y‖ := by
        have hs1_sq : (s₁ : ℂ) * (s₁ : ℂ) = 1 := by
          have : s₁ * s₁ = 1 := by
            rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₁ with h | h <;> simp [h]
          exact_mod_cast this
        have hs1_norm : ‖(s₁ : ℂ)‖ = 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast hs₁
        have hch_mul : Manuscript.D23.charF v₁ y * Manuscript.D23.charF (v₂ - v₁) y =
            Manuscript.D23.charF v₂ y := by
          rw [← Manuscript.D23.char_add, add_comm v₁, sub_add_cancel]
        have hfac : (s₁ : ℂ) * Manuscript.D23.charF v₁ y + (s₂ : ℂ) * Manuscript.D23.charF v₂ y =
            ((s₁ : ℂ) * Manuscript.D23.charF v₁ y) *
              ((1 : ℂ) + c * Manuscript.D23.charF (v₂ - v₁) y) := by
          rw [mul_add, mul_one]
          congr 1
          dsimp only [c]; push_cast
          calc (s₂ : ℂ) * Manuscript.D23.charF v₂ y
              = ((s₁ : ℂ) * (s₁ : ℂ)) * (s₂ : ℂ) * (Manuscript.D23.charF v₁ y * Manuscript.D23.charF (v₂ - v₁) y) := by
                rw [hs1_sq, one_mul, hch_mul]
            _ = (s₁ : ℂ) * Manuscript.D23.charF v₁ y * ((s₁ : ℂ) * (s₂ : ℂ) * Manuscript.D23.charF (v₂ - v₁) y) := by ring
        rw [hfac, norm_mul, norm_mul, hs1_norm, Manuscript.D23.char_norm, one_mul, one_mul]
      rw [hD_eval, norm_mul, hnorm_fac]
      have hposA : 0 < ‖Manuscript.D23.torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
      exact mul_div_mul_right _ _ hposA.ne'
    have hg_cont : Continuous (fun z : ℂ => Real.arsinh (‖(1 : ℂ) + z‖ / 4)) :=
      Real.continuous_arsinh.comp (((continuous_const.add continuous_id).norm).div_const 4)
    have hres := integral_comp_charF_eq
      (g := fun z : ℂ => Real.arsinh (‖(1 : ℂ) + z‖ / 4))
      (sub_ne_zero.mpr hv12.symm) hc_norm hg_cont
    exact (integral_congr_ae hxfn_ae).trans hres
  have hufn_int : Integrable (fun y : Torus m => mfn y - xfn y) volume := hmfn_int.sub hxfn_int
  have hslack : Manuscript.D23.logMeasure A + ∫ y : Torus m, (mfn y - xfn y) < (13 : ℝ) / 1000 := by
    rw [integral_sub hmfn_int hxfn_int]
    have hm_int_eq : (∫ y : Torus m, mfn y) = Manuscript.D23.logMeasure F - Manuscript.D23.logMeasure A := by
      dsimp only [mfn]; rw [integral_sub hℓ_int hA_int, ← hF_fub]; rfl
    rw [hm_int_eq, hxfn_eq]
    linarith [hlog, slack_lt_013]
  exact ⟨v₁, v₂, s₁, s₂, hv12, hs₁, hs₂, hD_eq, hufn_int,
    hpt.mono fun _ h => sub_nonneg.mpr h.2.2, hslack⟩

end FirstLimit
