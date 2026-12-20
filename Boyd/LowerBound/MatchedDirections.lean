module

public import Boyd.LowerBound.NewtonGeometry
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open MeasureTheory Filter Topology Real Finset UnitAddTorus Polynomial
open Manuscript.D23 Manuscript.D26

namespace FirstLimit

/-!
# Draft 27, Section 2.1–2.2: Coordinate Splitting, Fiber Fubini, and Excluding Alternative 2

Proves:
1. Coordinate splitting `headIdx`, `tailIdx`, `consIdx`, `liftY`, `layer`, and `fiberPoly` for
   `Laurent (Index (m + 1))`.
2. `logMeasure_eq_integral_fiberLog`: Fubini identity
   `logMeasure F = ∫ y : Torus m, Real.log ((fiberPoly F y).mahlerMeasure)`.
3. `logMeasure_nonneg`: `0 ≤ logMeasure P` for any nonzero `P : Laurent (Index s)`.
4. `exclude_alt2`: rules out Alternative 2 of Lemma `le:geo` when `logMeasure P ≤ Real.log rho`.
5. `good_matched_direction`: combines `reduce_to_full_rank`, `lemma_geo`, `extend_primitive_weight`,
   and `exclude_alt2` to produce the Alternative 1 coordinate system `(F, G, j)` used in the rest
   of Draft 27.
-/

/-! ### Part 1: Coordinate Splitting, Layers, and Fiber Polynomials -/

def headIdx {m : ℕ} (v : Index (m + 1)) : ℤ := ofLex v 0

def tailIdx {m : ℕ} (v : Index (m + 1)) : Index m := toLex (Fin.tail (ofLex v))

def consIdx {m : ℕ} (k : ℤ) (u : Index m) : Index (m + 1) := toLex (Fin.cons k (ofLex u))

lemma headIdx_consIdx {m : ℕ} (k : ℤ) (u : Index m) : headIdx (consIdx k u) = k := by
  simp [headIdx, consIdx]

lemma tailIdx_consIdx {m : ℕ} (k : ℤ) (u : Index m) : tailIdx (consIdx k u) = u := by
  apply ofLex.injective; ext i; simp [tailIdx, consIdx]

lemma consIdx_head_tail {m : ℕ} (v : Index (m + 1)) : consIdx (headIdx v) (tailIdx v) = v := by
  apply ofLex.injective; ext i
  cases i using Fin.cases <;> simp [consIdx, headIdx, tailIdx, Fin.tail]

lemma consIdx_add {m : ℕ} (k₁ k₂ : ℤ) (u₁ u₂ : Index m) :
    consIdx (k₁ + k₂) (u₁ + u₂) = consIdx k₁ u₁ + consIdx k₂ u₂ := by
  apply ofLex.injective; ext i
  cases i using Fin.cases <;> rfl

lemma headIdx_add {m : ℕ} (u v : Index (m + 1)) : headIdx (u + v) = headIdx u + headIdx v := rfl

lemma tailIdx_add {m : ℕ} (u v : Index (m + 1)) : tailIdx (u + v) = tailIdx u + tailIdx v := by
  apply ofLex.injective; ext i; rfl

def consIdx_zero_hom {m : ℕ} : Index m →+ Index (m + 1) :=
  { toFun := consIdx 0
    map_zero' := by apply ofLex.injective; ext i; cases i using Fin.cases <;> rfl
    map_add' := fun u v => by simpa using (consIdx_add 0 0 u v) }

/-- Embed a `Y`-polynomial `A : Laurent (Index m)` at `t`-degree `0` into `Laurent (Index (m + 1))`. -/
def liftY {m : ℕ} : Laurent (Index m) →+* Laurent (Index (m + 1)) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ consIdx_zero_hom

lemma liftY_single {m : ℕ} (u : Index m) (c : ℤ) :
    liftY (AddMonoidAlgebra.single u c) = AddMonoidAlgebra.single (consIdx 0 u) c :=
  AddMonoidAlgebra.mapDomain_single

lemma liftY_coeff {m : ℕ} (A : Laurent (Index m)) (v : Index (m + 1)) :
    (liftY A).coeff v = if headIdx v = 0 then A.coeff (tailIdx v) else 0 := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add]
    change (liftY p).coeff v + (liftY q).coeff v = _
    rw [hp, hq]
    split_ifs <;> simp
  | single u c =>
    rw [liftY_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h0 : headIdx v = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
      have hiff : v = consIdx 0 u ↔ tailIdx v = u := by
        constructor
        · intro hv; rw [hv, tailIdx_consIdx]
        · intro ht; rw [← consIdx_head_tail v, h0, ht]
      by_cases ht : tailIdx v = u
      · rw [ite_eq_left_iff.mpr fun h => absurd (hiff.mpr ht) h,
          ite_eq_left_iff.mpr fun h => absurd ht h]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) ht,
          ite_eq_right_iff.mpr fun h => absurd h ht]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h0,
        ite_eq_right_iff.mpr fun h => absurd (by rw [h, headIdx_consIdx]) h0]

/-- The `k`-th `t`-layer of `F : Laurent (Index (m + 1))` as a `Y`-Laurent polynomial. -/
def layer {m : ℕ} (F : Laurent (Index (m + 1))) (k : ℕ) : Laurent (Index m) :=
  ∑ v ∈ F.coeff.support.filter (fun v => headIdx v = (k : ℤ)),
    AddMonoidAlgebra.single (tailIdx v) (F.coeff v)

lemma layer_coeff {m : ℕ} (F : Laurent (Index (m + 1))) (k : ℕ) (u : Index m) :
    (layer F k).coeff u = F.coeff (consIdx (k : ℤ) u) := by
  unfold layer
  rw [laurent_coeff_finset_sum]
  by_cases hm : consIdx (k : ℤ) u ∈ F.coeff.support
  · have hmem : consIdx (k : ℤ) u ∈ F.coeff.support.filter (fun v => headIdx v = (k : ℤ)) :=
      mem_filter.mpr ⟨hm, headIdx_consIdx _ _⟩
    rw [Finset.sum_eq_single (consIdx (k : ℤ) u)]
    · rw [tailIdx_consIdx, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
    · intro v hv hne
      rw [mem_filter] at hv
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine ite_eq_right_iff.mpr fun hu => absurd ?_ hne
      rw [← consIdx_head_tail v, hv.2, ← hu]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [mem_filter] at hv
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine ite_eq_right_iff.mpr fun hu => ?_
    have hv_eq : v = consIdx (k : ℤ) u := by rw [← consIdx_head_tail v, hv.2, ← hu]
    exact (hm (hv_eq ▸ hv.1)).elim

lemma layer_add {m : ℕ} (F G : Laurent (Index (m + 1))) (k : ℕ) :
    layer (F + G) k = layer F k + layer G k := by
  ext u
  change (layer (F + G) k).coeff u = (layer F k).coeff u + (layer G k).coeff u
  rw [layer_coeff, layer_coeff, layer_coeff]; rfl

lemma layer_sub {m : ℕ} (F G : Laurent (Index (m + 1))) (k : ℕ) :
    layer (F - G) k = layer F k - layer G k := by
  ext u
  change (layer (F - G) k).coeff u = (layer F k).coeff u - (layer G k).coeff u
  rw [layer_coeff, layer_coeff, layer_coeff]; rfl

lemma layer_liftY_mul {m : ℕ} (A : Laurent (Index m)) (F : Laurent (Index (m + 1))) (k : ℕ) :
    layer (liftY A * F) k = A * layer F k := by
  ext u
  rw [layer_coeff, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum, Finsupp.sum]
  have hsupp : (liftY A).coeff.support = A.coeff.support.image (consIdx 0) := by
    ext v
    simp only [Finsupp.mem_support_iff, liftY_coeff, mem_image]
    constructor
    · intro hv
      by_cases h0 : headIdx v = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h0 h] at hv
        exact ⟨tailIdx v, hv, by rw [← h0, consIdx_head_tail]⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0] at hv; exact (hv rfl).elim
    · rintro ⟨w, hw, rfl⟩
      rw [headIdx_consIdx, tailIdx_consIdx, ite_eq_left rfl]; exact hw
  rw [hsupp, Finset.sum_image (fun a _ b _ h => by
    have := congrArg tailIdx h; simpa [tailIdx_consIdx] using this)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [liftY_coeff, headIdx_consIdx, tailIdx_consIdx, ite_eq_left rfl]
  rw [Finsupp.sum, Finsupp.sum]
  -- Match `F.coeff.support` terms with `consIdx 0 a + b = consIdx k u` to `(layer F k).coeff.support` terms with `a + w = u`.
  by_cases hmem : consIdx (k : ℤ) (u - a) ∈ F.coeff.support
  · have hmemL : u - a ∈ (layer F k).coeff.support := by
      rw [Finsupp.mem_support_iff, layer_coeff]; exact Finsupp.mem_support_iff.mp hmem
    rw [Finset.sum_eq_single (consIdx (k : ℤ) (u - a)), Finset.sum_eq_single (u - a)]
    · rw [← consIdx_add, zero_add, add_sub_cancel, ite_eq_left rfl, ite_eq_left rfl, layer_coeff]
    · intro w _ hne; exact ite_eq_right_iff.mpr fun h => absurd (by rw [← h, add_sub_cancel_left]) hne
    · intro h; exact absurd hmemL h
    · intro b _ hne
      refine ite_eq_right_iff.mpr fun h => absurd ?_ hne
      have hh : headIdx b = (k : ℤ) := by
        have := congrArg headIdx h
        rw [headIdx_add, headIdx_consIdx, zero_add, headIdx_consIdx] at this; exact this
      have ht : tailIdx b = u - a := by
        have := congrArg tailIdx h
        rw [tailIdx_add, tailIdx_consIdx, tailIdx_consIdx] at this
        rw [← this, add_sub_cancel_left]
      rw [← consIdx_head_tail b, hh, ht]
    · intro h; exact absurd hmem h
  · have hnotL : u - a ∉ (layer F k).coeff.support := by
      rw [Finsupp.mem_support_iff, layer_coeff]; exact fun h => hmem (Finsupp.mem_support_iff.mpr h)
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro w hw
      refine ite_eq_right_iff.mpr fun h => False.elim (hnotL ?_)
      have : w = u - a := by rw [← h, add_sub_cancel_left]
      exact this ▸ hw
    · intro b hb
      refine ite_eq_right_iff.mpr fun h => False.elim (hmem ?_)
      have hh : headIdx b = (k : ℤ) := by
        have := congrArg headIdx h
        rw [headIdx_add, headIdx_consIdx, zero_add, headIdx_consIdx] at this; exact this
      have ht : tailIdx b = u - a := by
        have := congrArg tailIdx h
        rw [tailIdx_add, tailIdx_consIdx, tailIdx_consIdx] at this
        rw [← this, add_sub_cancel_left]
      have : b = consIdx (k : ℤ) (u - a) := by rw [← consIdx_head_tail b, hh, ht]
      exact this ▸ hb

lemma charF_cons {m : ℕ} (v : Index (m + 1)) (t : UnitAddCircle) (y : Torus m) :
    charF v (Fin.cons t y) = (AddCircle.toCircle t : ℂ) ^ headIdx v * charF (tailIdx v) y := by
  simp only [charF, mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply]
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.cons_zero, headIdx]
    rw [AddCircle.toCircle_zsmul, Circle.coe_zpow]

lemma torusEval_liftY {m : ℕ} (A : Laurent (Index m)) (t : UnitAddCircle) (y : Torus m) :
    torusEval (liftY A) (Fin.cons t y) = torusEval A y := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp [torusEval]
  | add p q hp hq =>
    have hadd : ∀ {s : ℕ} (P Q : Laurent (Index s)) (x : Torus s),
        torusEval (P + Q) x = torusEval P x + torusEval Q x := fun P Q x => by
      rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_add]
    rw [map_add, hadd, hadd, hp, hq]
  | single u c =>
    rw [liftY_single, torusEval_single, torusEval_single, charF_cons, headIdx_consIdx,
      tailIdx_consIdx, zpow_zero, one_mul]

/-- The fiber polynomial `F_y(t) ∈ ℂ[X]` obtained by evaluating `Y = y` in `F(t, Y)` when `F` has
nonnegative `t`-exponents (`0 ≤ headIdx v` on `supp F`). -/
def fiberPoly {m : ℕ} (F : Laurent (Index (m + 1))) (y : Torus m) : Polynomial ℂ :=
  ∑ v ∈ F.coeff.support,
    Polynomial.C ((F.coeff v : ℂ) * charF (tailIdx v) y) * Polynomial.X ^ (headIdx v).toNat

lemma fiberPoly_coeff {m : ℕ} {F : Laurent (Index (m + 1))}
    (hF : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v) (y : Torus m) (k : ℕ) :
    (fiberPoly F y).coeff k = torusEval (layer F k) y := by
  unfold fiberPoly layer
  rw [Polynomial.finsetSum_coeff]
  have hte_sum : ∀ (S : Finset (Index (m + 1))) (f : Index (m + 1) → Laurent (Index m)),
      torusEval (∑ a ∈ S, f a) y = ∑ a ∈ S, torusEval (f a) y := fun S f => by
    rw [← evalHom_apply, map_sum]; simp_rw [evalHom_apply]
  rw [hte_sum]
  simp_rw [Polynomial.coeff_C_mul_X_pow, torusEval_single]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp only [mem_filter]
  refine and_congr_right fun hv => ?_
  have hnn := hF v hv
  omega

lemma fiberPoly_eval {m : ℕ} {F : Laurent (Index (m + 1))}
    (hF : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v) (y : Torus m) (t : UnitAddCircle) :
    (fiberPoly F y).eval (AddCircle.toCircle t : ℂ) = torusEval F (Fin.cons t y) := by
  unfold fiberPoly
  conv_rhs => rw [laurent_eq_sum_single F]
  have hte_sum : ∀ (S : Finset (Index (m + 1))) (f : Index (m + 1) → Laurent (Index (m + 1))),
      torusEval (∑ a ∈ S, f a) (Fin.cons t y) = ∑ a ∈ S, torusEval (f a) (Fin.cons t y) := fun S f => by
    rw [← evalHom_apply, map_sum]; simp_rw [evalHom_apply]
  rw [hte_sum]
  change (Polynomial.evalRingHom (AddCircle.toCircle t : ℂ)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  change Polynomial.eval (AddCircle.toCircle t : ℂ)
      (Polynomial.C ((F.coeff v : ℂ) * charF (tailIdx v) y) * Polynomial.X ^ (headIdx v).toNat) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    torusEval_single, charF_cons]
  have hnn := hF v hv
  have hzpow : ((AddCircle.toCircle t : ℂ) ^ headIdx v) =
      (AddCircle.toCircle t : ℂ) ^ (headIdx v).toNat := by
    conv_lhs => rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  rw [hzpow]; ring

lemma fiberPoly_eval_norm_eq {m : ℕ} {F G : Laurent (Index (m + 1))}
    (hF : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v) (hG : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (heq : ∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖)
    (y : Torus m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(fiberPoly F y).eval z‖ = ‖(fiberPoly G y).eval z‖ := by
  let t : UnitAddCircle := ((Complex.arg z / (2 * π) : ℝ) : UnitAddCircle)
  have hzC : (AddCircle.toCircle t : ℂ) = z := by
    dsimp only [t]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have harg : (↑(2 * π / (1 : ℝ) * (Complex.arg z / (2 * π))) : ℂ) * Complex.I =
        (Complex.arg z : ℂ) * Complex.I := by
      congr 1; exact_mod_cast (by field_simp [pi_ne_zero] : 2 * π / (1 : ℝ) * (Complex.arg z / (2 * π)) = Complex.arg z)
    rw [harg]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h
  rw [← hzC, fiberPoly_eval hF y t, fiberPoly_eval hG y t, heq (Fin.cons t y)]

/-- Fiber logarithmic Mahler measure `ℓ(y) = log M(F_y)`. -/
def fiberLog {m : ℕ} (F : Laurent (Index (m + 1))) (y : Torus m) : ℝ :=
  Real.log ((fiberPoly F y).mahlerMeasure)

private lemma circleAverage_eq_unitCircle' (f : ℂ → ℝ) :
    circleAverage f 0 1 = ∫ t : UnitAddCircle, f (AddCircle.toCircle t : ℂ) := by
  rw [circleAverage_def, smul_eq_mul]
  let g (θ : ℝ) : ℝ := f (circleMap 0 1 θ)
  have hsub := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := (1 : ℝ))
    (show 2 * π ≠ 0 by positivity)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ = _
  rw [← hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcircle : ∀ x : ℝ, g (2 * π * x) = f (AddCircle.toCircle (x : UnitAddCircle) : ℂ) := fun x => by
    dsimp only [g]; congr 1
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    congr 1; push_cast; ring
  simp_rw [hcircle]
  change ∫ x in Set.Ioc (0 : ℝ) 1, f (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
    ∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t : ℂ) ∂AddCircle.haarAddCircle
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have h := AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
    (fun t : UnitAddCircle => f (AddCircle.toCircle t : ℂ))
  rwa [zero_add] at h

/-- Fubini identity: `logMeasure F = ∫ y, fiberLog F y`, and `fiberLog F` is integrable. -/
theorem logMeasure_eq_integral_fiberLog {m : ℕ} {F : Laurent (Index (m + 1))}
    (hF0 : F ≠ 0) (hF : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v) :
    Integrable (fiberLog F) volume ∧ logMeasure F = ∫ y : Torus m, fiberLog F y := by
  let e : Torus (m + 1) ≃ᵐ UnitAddCircle × Torus m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => UnitAddCircle) 0
  have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
  have he_symm : ∀ p : UnitAddCircle × Torus m, e.symm p = Fin.cons p.1 p.2 := fun p => by
    ext i
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hint_F : Integrable (fun x : Torus (m + 1) => Real.log ‖torusEval F x‖) volume :=
    (log_integrable hF0).1
  have hint_prod : Integrable (fun p : UnitAddCircle × Torus m =>
      Real.log ‖torusEval F (Fin.cons p.1 p.2)‖) (volume.prod volume) := by
    have h1 := hmp_symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hint_F
    simpa only [Function.comp_def, he_symm] using h1
  have hinner : ∀ y : Torus m,
      (∫ t : UnitAddCircle, Real.log ‖torusEval F (Fin.cons t y)‖) = fiberLog F y := fun y => by
    unfold fiberLog
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Polynomial.logMahlerMeasure_def,
      circleAverage_eq_unitCircle']
    congr 1; funext t; rw [fiberPoly_eval hF y t]
  have hint_y : Integrable (fiberLog F) volume := by
    have h1 := hint_prod.integral_prod_right
    simpa only [hinner] using h1
  refine ⟨hint_y, ?_⟩
  unfold logMeasure
  rw [← hmp_symm.integral_comp e.symm.measurableEmbedding (fun x => Real.log ‖torusEval F x‖)]
  simp_rw [he_symm]
  rw [integral_prod_symm _ hint_prod]
  simp_rw [hinner]

/-- Every nonzero integral Laurent polynomial has `0 ≤ logMeasure P`. -/
theorem logMeasure_nonneg {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0) :
    0 ≤ logMeasure P := by
  have hPs : P.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hP (AddMonoidAlgebra.ext h))
  obtain ⟨w, hw⟩ := Manuscript.D23.direction P.coeff.support
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image P.coeff.support (proj w) hPs
  have hstrict : ∀ u ∈ P.coeff.support, u ≠ v → proj w v < proj w u := fun u hu hne =>
    lt_of_le_of_ne (hmin u hu) fun heq => hne (hw hu hv heq.symm)
  have h1 : (1 : ℝ) ≤ |(P.coeff v : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hv)
  calc (0 : ℝ) = Real.log 1 := Real.log_one.symm
    _ ≤ Real.log |(P.coeff v : ℝ)| := Real.log_le_log zero_lt_one h1
    _ ≤ logMeasure P := vertex_coeff_log_le hP hv hstrict

/-! ### Part 2: Elementary Convexity / Tangent-Line Inequalities for Section 2.2 -/

/-- Concavity tangent-line inequality for `x ↦ log (1 - exp (-2 x))` on `(0, ∞)`. -/
private lemma log_one_sub_exp_neg_two_le {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.log (1 - Real.exp (-2 * x)) ≤
      Real.log (1 - Real.exp (-2 * x₀)) +
        (2 * Real.exp (-2 * x₀) / (1 - Real.exp (-2 * x₀))) * (x - x₀) := by
  let φ : ℝ → ℝ := fun t => Real.log (1 - Real.exp (-2 * t))
  let φ' : ℝ → ℝ := fun t => 2 * Real.exp (-2 * t) / (1 - Real.exp (-2 * t))
  have hpos_arg : ∀ t > 0, 0 < 1 - Real.exp (-2 * t) := fun t ht => by
    have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hderiv : ∀ t > 0, HasDerivAt φ (φ' t) t := fun t ht => by
    have h1 : HasDerivAt (fun u : ℝ => -2 * u) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * t) * (-2)) t :=
      h1.exp
    have h3 : HasDerivAt (fun u : ℝ => 1 - Real.exp (-2 * u)) (0 - Real.exp (-2 * t) * (-2)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h2
    have h4 := h3.log (hpos_arg t ht).ne'
    convert h4 using 1
    dsimp only [φ']; ring
  have hanti : ∀ {a b : ℝ}, 0 < a → a ≤ b → φ' b ≤ φ' a := fun {a b} ha hab => by
    dsimp only [φ']
    have ha' : 0 < 1 - Real.exp (-2 * a) := hpos_arg a ha
    have hb' : 0 < 1 - Real.exp (-2 * b) := hpos_arg b (ha.trans_le hab)
    rw [div_le_div_iff₀ hb' ha']
    have hexp : Real.exp (-2 * b) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn φ (Set.Icc x x₀) := fun t ht =>
      (hderiv t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x x₀, HasDerivAt φ (φ' t) t := fun t ht =>
      hderiv t (hx.trans ht.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hdiff
    have hle : φ' x₀ ≤ φ' c := hanti (hx.trans hc.1) hc.2.le
    have hdiff_eq : φ x₀ - φ x = φ' c * (x₀ - x) := by
      have hne : x₀ - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope]; field_simp [hne]
    have hmul : φ' x₀ * (x₀ - x) ≤ φ' c * (x₀ - x) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    change φ x ≤ φ x₀ + φ' x₀ * (x - x₀)
    linarith
  · simp
  · have hcont : ContinuousOn φ (Set.Icc x₀ x) := fun t ht =>
      (hderiv t (hx₀.trans_le ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt φ (φ' t) t := fun t ht =>
      hderiv t (hx₀.trans ht.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hcont hdiff
    have hle : φ' c ≤ φ' x₀ := hanti hx₀ hc.1.le
    have hdiff_eq : φ x - φ x₀ = φ' c * (x - x₀) := by
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [hslope]; field_simp [hne]
    have hmul : φ' c * (x - x₀) ≤ φ' x₀ * (x - x₀) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    change φ x ≤ φ x₀ + φ' x₀ * (x - x₀)
    linarith

/-- Algebraic inequality `4 (α + β)^3 ≥ 27 α^2 β` for `α, β ≥ 0` giving
`3 log ((α + β) / 2) ≥ 3 log (3 / 2) + 2 (log α - log 2) + log β` when `α, β > 0`. -/
private lemma log_half_sum_ge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    3 * Real.log (3 / 2) + 2 * (Real.log α - Real.log 2) + Real.log β ≤
      3 * Real.log ((α + β) / 2) := by
  have halg : (3 / 2 : ℝ) ^ 3 * (α / 2) ^ 2 * β ≤ ((α + β) / 2) ^ 3 := by
    have hdiff : ((α + β) / 2) ^ 3 - (3 / 2 : ℝ) ^ 3 * (α / 2) ^ 2 * β =
        (α - 2 * β) ^ 2 * (4 * α + β) / 32 := by ring
    have hnn : 0 ≤ (α - 2 * β) ^ 2 * (4 * α + β) / 32 := by positivity
    linarith
  have hlog := Real.log_le_log (by positivity) halg
  rw [Real.log_mul (by positivity) hβ.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div hα.ne' (by norm_num)] at hlog
  push_cast at hlog
  linarith

/-- If `a * conj b` is real (`(a * starRingEnd ℂ b).im = 0`), then
`‖a + b‖ + ‖a - b‖ = 2 * max ‖a‖ ‖b‖`. -/
private lemma norm_add_add_norm_sub_of_im_zero {a b : ℂ} (him : (a * starRingEnd ℂ b).im = 0) :
    ‖a + b‖ + ‖a - b‖ = 2 * max ‖a‖ ‖b‖ := by
  set r : ℝ := (a * starRingEnd ℂ b).re
  have hr_sq : r ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have h1 : ‖a * starRingEnd ℂ b‖ ^ 2 = r ^ 2 + (a * starRingEnd ℂ b).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [r]; ring
    rw [him, zero_pow (by norm_num), add_zero, norm_mul, Complex.norm_conj, mul_pow] at h1
    exact h1.symm
  have hadd_sq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * r := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, r,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hsub_sq : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * r := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, r,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hcases : r = ‖a‖ * ‖b‖ ∨ r = -(‖a‖ * ‖b‖) := by
    have h0 : (r - ‖a‖ * ‖b‖) * (r + ‖a‖ * ‖b‖) = 0 := by nlinarith [hr_sq]
    rcases mul_eq_zero.mp h0 with h | h
    · left; linarith
    · right; linarith
  have hnorm_sum : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x + y + |x - y| = 2 * max x y := by
    intro x y _ _
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rcases hcases with hr_pos | hr_neg
  · have h1 : ‖a + b‖ = ‖a‖ + ‖b‖ := by
      have hsq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by nlinarith [hadd_sq, hr_pos]
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
    have h2 : ‖a - b‖ = |‖a‖ - ‖b‖| := by
      have hsq : ‖a - b‖ ^ 2 = |‖a‖ - ‖b‖| ^ 2 := by rw [sq_abs]; nlinarith [hsub_sq, hr_pos]
      nlinarith [norm_nonneg (a - b), abs_nonneg (‖a‖ - ‖b‖)]
    rw [h1, h2, hnorm_sum (norm_nonneg a) (norm_nonneg b)]
  · have h1 : ‖a - b‖ = ‖a‖ + ‖b‖ := by
      have hsq : ‖a - b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by nlinarith [hsub_sq, hr_neg]
      nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]
    have h2 : ‖a + b‖ = |‖a‖ - ‖b‖| := by
      have hsq : ‖a + b‖ ^ 2 = |‖a‖ - ‖b‖| ^ 2 := by rw [sq_abs]; nlinarith [hadd_sq, hr_neg]
      nlinarith [norm_nonneg (a + b), abs_nonneg (‖a‖ - ‖b‖)]
    rw [h1, h2, add_comm, hnorm_sum (norm_nonneg a) (norm_nonneg b)]

/-- `Real.log rho < Real.log (3 / 2)` (follows from `log_rho_lt` and `exp 0.32309 < 3/2`). -/
private lemma log_rho_lt_log_three_halves : Real.log rho < Real.log (3 / 2) := by
  have hexp : Real.exp (32309 / 100000 : ℝ) < 3 / 2 := by
    have hbd := Real.exp_bound (x := (32309 / 100000 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    have hup := (abs_le.mp hbd).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hup
    norm_num at hup ⊢
    linarith only [hup]
  have h1 : Real.log rho < 32309 / 100000 := log_rho_lt
  have h2 : (32309 / 100000 : ℝ) < Real.log (3 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact hexp
  exact h1.trans h2

/-! ### Part 3: Excluding Alternative 2 of Lemma `le:geo` -/

/-- Generic directions in `Fin m → ℝ` exposing a unique vertex of `A` and `B` with `dotW u n_tail ≠ 0`. -/
private lemma exists_common_exposed_vertices {m : ℕ} {A B : Laurent (Index m)}
    (hA : A ≠ 0) (hB : B ≠ 0) {n_tail : Index m} (hn : n_tail ≠ 0)
    (hvert : ∀ u : Fin m → ℝ, dotW u n_tail ≠ 0 → facePoly u A = facePoly u B) :
    ∃ (u : Fin m → ℝ) (v_min v_max : Index m),
      dotW u n_tail ≠ 0 ∧
      v_min ∈ A.coeff.support ∧ v_min ∈ B.coeff.support ∧
      A.coeff v_min = B.coeff v_min ∧
      (∀ v ∈ A.coeff.support, v ≠ v_min → dotW u v_min < dotW u v) ∧
      (∀ v ∈ B.coeff.support, v ≠ v_min → dotW u v_min < dotW u v) ∧
      v_max ∈ A.coeff.support ∧ v_max ∈ B.coeff.support ∧
      A.coeff v_max = B.coeff v_max ∧
      (∀ v ∈ A.coeff.support, v ≠ v_max → dotW (-u) v_max < dotW (-u) v) ∧
      (∀ v ∈ B.coeff.support, v ≠ v_max → dotW (-u) v_max < dotW (-u) v) := by
  classical
  let S_all : Finset (Index m) := A.coeff.support ∪ B.coeff.support
  let bad_vecs : Finset (Index m) :=
    (((S_all ×ˢ S_all).image (fun p => p.1 - p.2)).filter (· ≠ 0)) ∪ {n_tail}
  -- Avoid all pairwise differences and `n_tail` via a real Vandermonde weight `(1, t, t^2, ...)`.
  have hbad_ne : ∀ v ∈ bad_vecs, v ≠ 0 := by
    intro v hv
    simp only [bad_vecs, mem_union, mem_filter, mem_singleton] at hv
    rcases hv with h | rfl
    · exact h.2
    · exact hn
  let poly : Index m → Polynomial ℝ := fun v =>
    ∑ i : Fin m, Polynomial.C (ofLex v i : ℝ) * Polynomial.X ^ i.1
  have hpoly_ne : ∀ v ∈ bad_vecs, poly v ≠ 0 := by
    intro v hv hp0
    apply hbad_ne v hv
    apply ofLex.injective; ext i
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff i.1) hp0
    change (∑ j : Fin m, Polynomial.C (ofLex v j : ℝ) * Polynomial.X ^ j.1).coeff i.1 = 0 at hc
    rw [Polynomial.finsetSum_coeff] at hc
    rw [Finset.sum_eq_single i] at hc
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hc; exact_mod_cast hc
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hne]
    · intro h; exact (h (mem_univ i)).elim
  have hpoly_eval : ∀ (v : Index m) (t : ℝ),
      (poly v).eval t = dotW (fun i : Fin m => t ^ i.1) v := fun v t => by
    change (Polynomial.evalRingHom t) (∑ j : Fin m, Polynomial.C (ofLex v j : ℝ) * Polynomial.X ^ j.1) = _
    rw [map_sum]; unfold dotW
    refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.eval t (Polynomial.C (ofLex v i : ℝ) * Polynomial.X ^ i.1) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  let bad_roots : Finset ℝ := bad_vecs.biUnion (fun v => (poly v).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad_roots
  let u : Fin m → ℝ := fun i => t ^ i.1
  have hu_avoid : ∀ v ∈ bad_vecs, dotW u v ≠ 0 := fun v hv h0 => by
    apply ht
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne v hv), Polynomial.IsRoot.def, hpoly_eval]
    exact h0
  have hu_n : dotW u n_tail ≠ 0 := hu_avoid n_tail (mem_union_right _ (mem_singleton_self _))
  have hnegu_n : dotW (-u) n_tail ≠ 0 := by rw [dotW_neg_left]; exact neg_ne_zero.mpr hu_n
  have hface_pos := hvert u hu_n
  have hface_neg := hvert (-u) hnegu_n
  -- Helper: under `u` (or `-u`), the face of `A` and `B` is a common exposed singleton.
  have hsingle : ∀ (w : Fin m → ℝ), (∀ x ∈ S_all, ∀ y ∈ S_all, x ≠ y → dotW w x ≠ dotW w y) →
      facePoly w A = facePoly w B →
      ∃ v₀ : Index m, v₀ ∈ A.coeff.support ∧ v₀ ∈ B.coeff.support ∧ A.coeff v₀ = B.coeff v₀ ∧
        (∀ v ∈ A.coeff.support, v ≠ v₀ → dotW w v₀ < dotW w v) ∧
        (∀ v ∈ B.coeff.support, v ≠ v₀ → dotW w v₀ < dotW w v) := by
    intro w hsep hfeq
    obtain ⟨vA, hvA, hminA⟩ := exists_mem_minWeight w hA
    obtain ⟨vB, hvB, hminB⟩ := exists_mem_minWeight w hB
    have hA_supp : (facePoly w A).coeff.support = {vA} := by
      ext v
      rw [facePoly_support, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, hmv⟩
        by_contra hne
        exact hsep v (mem_union_left _ hv) vA (mem_union_left _ hvA) hne (hmv.trans hminA.symm)
      · rintro rfl; exact ⟨hvA, hminA⟩
    have hB_supp : (facePoly w B).coeff.support = {vB} := by
      ext v
      rw [facePoly_support, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, hmv⟩
        by_contra hne
        exact hsep v (mem_union_right _ hv) vB (mem_union_right _ hvB) hne (hmv.trans hminB.symm)
      · rintro rfl; exact ⟨hvB, hminB⟩
    have hv_eq : vA = vB := by
      have hs : ({vA} : Finset (Index m)) = {vB} := by rw [← hA_supp, ← hB_supp, hfeq]
      exact Finset.singleton_injective hs
    subst hv_eq
    have hc_eq : A.coeff vA = B.coeff vA := by
      have hc := congrArg (fun R : Laurent (Index m) => R.coeff vA) hfeq
      rw [facePoly_coeff, facePoly_coeff, ite_eq_left_iff.mpr fun h => absurd hminA h,
        ite_eq_left_iff.mpr fun h => absurd hminB h] at hc
      exact hc
    refine ⟨vA, hvA, hvB, hc_eq, fun v hv hne => ?_, fun v hv hne => ?_⟩
    · exact lt_of_le_of_ne (hminA ▸ minWeight_le w hv)
        (fun h => hsep vA (mem_union_left _ hvA) v (mem_union_left _ hv) hne.symm h)
    · exact lt_of_le_of_ne (hminB ▸ minWeight_le w hv)
        (fun h => hsep vA (mem_union_right _ hvB) v (mem_union_right _ hv) hne.symm h)
  have hsep_u : ∀ x ∈ S_all, ∀ y ∈ S_all, x ≠ y → dotW u x ≠ dotW u y := fun x hx y hy hne heq => by
    have hmem : x - y ∈ bad_vecs := mem_union_left _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩, sub_ne_zero.mpr hne⟩)
    exact hu_avoid _ hmem (by rw [dotW_sub]; linarith)
  have hsep_negu : ∀ x ∈ S_all, ∀ y ∈ S_all, x ≠ y → dotW (-u) x ≠ dotW (-u) y := fun x hx y hy hne heq => by
    rw [dotW_neg_left, dotW_neg_left] at heq
    exact hsep_u x hx y hy hne (neg_inj.mp heq)
  obtain ⟨v_min, h1, h2, h3, h4, h5⟩ := hsingle u hsep_u hface_pos
  obtain ⟨v_max, h6, h7, h8, h9, h10⟩ := hsingle (-u) hsep_negu hface_neg
  exact ⟨u, v_min, v_max, hu_n, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- If `A, B` are both reciprocal and agree at common exposed min/max vertices, their reflection
centers and signs coincide. -/
private lemma reciprocal_params_agree {m : ℕ} {A B : Laurent (Index m)}
    (hA : A ≠ 0) (hB : B ≠ 0) {n_tail : Index m} (hn : n_tail ≠ 0)
    (hvert : ∀ u : Fin m → ℝ, dotW u n_tail ≠ 0 → facePoly u A = facePoly u B)
    {εA εB : ℤ} {cA cB : Index m}
    (hεA : εA = 1 ∨ εA = -1) (hεB : εB = 1 ∨ εB = -1)
    (hrecA : FirstLimit.Sparse.invert A = AddMonoidAlgebra.single cA εA * A)
    (hrecB : FirstLimit.Sparse.invert B = AddMonoidAlgebra.single cB εB * B) :
    εA = εB ∧ cA = cB := by
  obtain ⟨u, v_min, v_max, _, hvminA, hvminB, hcmin, hminA, hminB,
    hvmaxA, hvmaxB, hcmax, hmaxA, hmaxB⟩ := exists_common_exposed_vertices hA hB hn hvert
  have hcalc : ∀ (R : Laurent (Index m)) (ε : ℤ) (c : Index m),
      R ≠ 0 → (ε = 1 ∨ ε = -1) →
      FirstLimit.Sparse.invert R = AddMonoidAlgebra.single c ε * R →
      v_min ∈ R.coeff.support → v_max ∈ R.coeff.support →
      (∀ v ∈ R.coeff.support, v ≠ v_min → dotW u v_min < dotW u v) →
      (∀ v ∈ R.coeff.support, v ≠ v_max → dotW (-u) v_max < dotW (-u) v) →
      c = -(v_max + v_min) ∧ R.coeff v_max = ε * R.coeff v_min := by
    intro R ε c hR hε hrec hmin_mem hmax_mem hmin_str hmax_str
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hface_min : facePoly u R = AddMonoidAlgebra.single v_min (R.coeff v_min) := by
      have hm : minWeight u R = dotW u v_min :=
        le_antisymm (minWeight_le u hmin_mem) (by
          obtain ⟨v, hv, hmv⟩ := exists_mem_minWeight u hR; rw [← hmv]
          by_cases h : v = v_min
          · rw [h]
          · exact (hmin_str v hv h).le)
      ext v
      rw [facePoly_coeff, hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hv : v = v_min
      · subst hv; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hv]
        by_cases hmR : v ∈ R.coeff.support
        · exact ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt (hmin_str v hmR hv))
        · rw [Finsupp.notMem_support_iff.mp hmR, ite_self]
    have hface_max : facePoly (-u) R = AddMonoidAlgebra.single v_max (R.coeff v_max) := by
      have hm : minWeight (-u) R = dotW (-u) v_max :=
        le_antisymm (minWeight_le (-u) hmax_mem) (by
          obtain ⟨v, hv, hmv⟩ := exists_mem_minWeight (-u) hR; rw [← hmv]
          by_cases h : v = v_max
          · rw [h]
          · exact (hmax_str v hv h).le)
      ext v
      rw [facePoly_coeff, hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hv : v = v_max
      · subst hv; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hv]
        by_cases hmR : v ∈ R.coeff.support
        · exact ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt (hmax_str v hmR hv))
        · rw [Finsupp.notMem_support_iff.mp hmR, ite_self]
    have hfeq := congrArg (facePoly u) hrec
    rw [facePoly_invert u hR, facePoly_single_mul u hε_ne c hR, hface_min, hface_max,
      invert_single, AddMonoidAlgebra.single_mul_single] at hfeq
    have hneg_eq : -v_max = c + v_min := by
      by_contra hne
      have hc := congrArg (fun S : Laurent (Index m) => S.coeff (-v_max)) hfeq
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_left rfl, ite_eq_right_iff.mpr fun h => absurd h hne] at hc
      exact Finsupp.mem_support_iff.mp hmax_mem hc
    have hc_eq : c = -(v_max + v_min) := by
      calc c = (c + v_min) - v_min := by abel
        _ = (-v_max) - v_min := by rw [← hneg_eq]
        _ = -(v_max + v_min) := by abel
    have hcoeff_eq : R.coeff v_max = ε * R.coeff v_min := by
      have hc := congrArg (fun S : Laurent (Index m) => S.coeff (-v_max)) hfeq
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_left rfl, ite_eq_left hneg_eq] at hc
      exact hc
    exact ⟨hc_eq, hcoeff_eq⟩
  obtain ⟨hcA, heqA⟩ := hcalc A εA cA hA hεA hrecA hvminA hvmaxA hminA hmaxA
  obtain ⟨hcB, heqB⟩ := hcalc B εB cB hB hεB hrecB hvminB hvmaxB hminB hmaxB
  have hε_eq : εA = εB := by
    have h1 : εA * A.coeff v_min = εB * A.coeff v_min := by
      rw [← heqA, hcmax, heqB, hcmin]
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hvminA) h1
  exact ⟨hε_eq, hcA.trans hcB.symm⟩

/-- Subcase 2a of `exclude_alt2`: `A * invert A ≠ B * invert B`. -/
private lemma exclude_alt2_unequal_mod {m : ℕ} {A B : Laurent (Index m)}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB_ne : A ≠ B)
    {n_tail : Index m} (hn : n_tail ≠ 0)
    (hvert : ∀ u : Fin m → ℝ, dotW u n_tail ≠ 0 → facePoly u A = facePoly u B)
    (hmax_int : Integrable (fun y : Torus m => Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) volume)
    (hH_le_rho : (∫ y : Torus m, Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) ≤ Real.log rho)
    (hmod : A * FirstLimit.Sparse.invert A ≠ B * FirstLimit.Sparse.invert B) :
    False := by
  classical
  have hA_int := (log_integrable hA0).1
  have hB_int := (log_integrable hB0).1
  have hA_ae := (log_integrable hA0).2
  have hB_ae := (log_integrable hB0).2
  set H : ℝ := ∫ y : Torus m, Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)
  have hlogA_le_H : logMeasure A ≤ H := by
    refine integral_mono_ae hA_int hmax_int ?_
    filter_upwards [hA_ae] with y hyA
    exact Real.log_le_log (norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)) (le_max_left _ _)
  have hlog_rho_lt2 : Real.log rho < Real.log 2 :=
    log_rho_lt_log_three_halves.trans (Real.log_lt_log (by norm_num) (by norm_num))
  -- `D := A A^* - B B^* ≠ 0`.
  set D : Laurent (Index m) := A * FirstLimit.Sparse.invert A - B * FirstLimit.Sparse.invert B
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hmod
  have hD_ae := (log_integrable hD_ne).2
  have hD_int := (log_integrable hD_ne).1
  have hD_eval : ∀ y : Torus m,
      ‖torusEval D y‖ = |‖torusEval A y‖ ^ 2 - ‖torusEval B y‖ ^ 2| := fun y => by
    have hsub : torusEval D y =
        torusEval (A * FirstLimit.Sparse.invert A) y - torusEval (B * FirstLimit.Sparse.invert B) y := by
      rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_sub]
    rw [hsub, Manuscript.D23.eval_mul, Manuscript.D23.eval_mul, torusEval_invert, torusEval_invert,
      Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let xfn : Torus m → ℝ := fun y =>
    2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖) -
      Real.log ‖torusEval A y‖ - Real.log ‖torusEval B y‖
  have hxfn_int : Integrable xfn volume :=
    ((hmax_int.const_mul 2).sub hA_int).sub hB_int
  have hxfn_pos : ∀ᵐ y : Torus m, 0 < xfn y := by
    filter_upwards [hA_ae, hB_ae, hD_ae] with y hyA hyB hyD
    have hposA : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
    have hposB : 0 < ‖torusEval B y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyB)
    rw [hD_eval y, abs_ne_zero, sub_ne_zero] at hyD
    have hne_norm : ‖torusEval A y‖ ≠ ‖torusEval B y‖ := fun heq => hyD (by rw [heq])
    dsimp only [xfn]
    rcases lt_or_gt_of_ne hne_norm with hlt | hgt
    · rw [max_eq_right hlt.le]
      have := Real.log_lt_log hposA hlt; linarith
    · rw [max_eq_left hgt.le]
      have := Real.log_lt_log hposB hgt; linarith
  have hx₀_eq : (∫ y : Torus m, xfn y) = 2 * H - logMeasure A - logMeasure B := by
    dsimp only [xfn]
    have h1 : Integrable (fun y : Torus m => 2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) volume :=
      hmax_int.const_mul 2
    have h2 : Integrable (fun y : Torus m => 2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖) -
        Real.log ‖torusEval A y‖) volume := h1.sub hA_int
    rw [integral_sub h2 hB_int, integral_sub h1 hA_int, integral_const_mul]
    rfl
  set x₀ : ℝ := 2 * H - logMeasure A - logMeasure B
  have hx₀_pos : 0 < x₀ := by
    rw [← hx₀_eq]
    by_contra hle
    push Not at hle
    have h0 : ∫ y : Torus m, xfn y = 0 :=
      le_antisymm hle (integral_nonneg_of_ae (hxfn_pos.mono fun _ h => h.le))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hxfn_pos.mono fun _ h => h.le) hxfn_int).mp h0
    obtain ⟨y, hy1, hy2⟩ := (hxfn_pos.and hae0).exists
    exact hy1.ne' hy2
  have hD_log_le : ∀ᵐ y : Torus m,
      Real.log ‖torusEval D y‖ ≤
        2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖) +
        Real.log (1 - Real.exp (-2 * x₀)) +
        (2 * Real.exp (-2 * x₀) / (1 - Real.exp (-2 * x₀))) * (xfn y - x₀) := by
    filter_upwards [hA_ae, hB_ae, hD_ae, hxfn_pos] with y hyA hyB hyD hxy
    have hposA : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
    have hposB : 0 < ‖torusEval B y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyB)
    set a := ‖torusEval A y‖
    set b := ‖torusEval B y‖
    set M := max a b
    have hM_pos : 0 < M := lt_of_lt_of_le hposA (le_max_left a b)
    have hprod_eq : a ^ 2 * b ^ 2 / M ^ 4 = Real.exp (-2 * xfn y) := by
      dsimp only [xfn, a, b, M]
      have harg : -2 * (2 * Real.log M - Real.log a - Real.log b) =
          Real.log (a ^ 2 * b ^ 2 / M ^ 4) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [harg, Real.exp_log (by positivity)]
    have hD_eq : |a ^ 2 - b ^ 2| = M ^ 2 * (1 - Real.exp (-2 * xfn y)) := by
      rw [← hprod_eq]
      rcases le_total a b with hab | hba
      · have hM : M = b := max_eq_right hab
        rw [hM, abs_of_nonpos (by nlinarith : a ^ 2 - b ^ 2 ≤ 0)]
        field_simp [hposB.ne']; ring
      · have hM : M = a := max_eq_left hba
        rw [hM, abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)]
        field_simp [hposA.ne']
    have h1m_pos : 0 < 1 - Real.exp (-2 * xfn y) := by
      have : Real.exp (-2 * xfn y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [hD_eval y, hD_eq, Real.log_mul (by positivity) h1m_pos.ne', Real.log_pow]
    push_cast
    have htan := log_one_sub_exp_neg_two_le hxy hx₀_pos
    linarith
  have hi1 : Integrable (fun y : Torus m => 2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) volume :=
    hmax_int.const_mul 2
  have hi2 : Integrable (fun y : Torus m => 2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖) +
      Real.log (1 - Real.exp (-2 * x₀))) volume := hi1.add (integrable_const _)
  have hi3 : Integrable (fun y : Torus m => xfn y - x₀) volume := hxfn_int.sub (integrable_const _)
  have hi4 : Integrable (fun y : Torus m =>
      (2 * Real.exp (-2 * x₀) / (1 - Real.exp (-2 * x₀))) * (xfn y - x₀)) volume := hi3.const_mul _
  have hrhs_int : Integrable (fun y : Torus m =>
      2 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖) +
      Real.log (1 - Real.exp (-2 * x₀)) +
      (2 * Real.exp (-2 * x₀) / (1 - Real.exp (-2 * x₀))) * (xfn y - x₀)) volume := hi2.add hi4
  have hint_D := integral_mono_ae hD_int hrhs_int hD_log_le
  rw [integral_add hi2 hi4, integral_add hi1 (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub hxfn_int (integrable_const _),
    integral_const, probReal_univ, one_smul, hx₀_eq, sub_self, mul_zero, add_zero] at hint_D
  have hD_nn : 0 ≤ logMeasure D := logMeasure_nonneg hD_ne
  change logMeasure D ≤ 2 * H + Real.log (1 - Real.exp (-2 * x₀)) at hint_D
  have h1m_x0 : 0 < 1 - Real.exp (-2 * x₀) := by
    have : Real.exp (-2 * x₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hle_exp : 1 ≤ Real.exp (2 * H) * (1 - Real.exp (-2 * x₀)) := by
    have h0 : (0 : ℝ) ≤ 2 * H + Real.log (1 - Real.exp (-2 * x₀)) := hD_nn.trans hint_D
    have he := Real.exp_le_exp.mpr h0
    rw [Real.exp_zero, Real.exp_add, Real.exp_log h1m_x0] at he
    exact he
  have hexp_prod : Real.exp (2 * (logMeasure A + logMeasure B)) ≤ Real.exp (4 * H) - Real.exp (2 * H) := by
    have hmul := mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos (2 * H)).le
    have h1 : Real.exp (2 * H) * (Real.exp (2 * H) * (1 - Real.exp (-2 * x₀))) =
        Real.exp (4 * H) - Real.exp (2 * (logMeasure A + logMeasure B)) := by
      have ha : Real.exp (2 * H) * Real.exp (2 * H) = Real.exp (4 * H) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (4 * H) * Real.exp (-2 * x₀) = Real.exp (2 * (logMeasure A + logMeasure B)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [x₀]; ring
      calc Real.exp (2 * H) * (Real.exp (2 * H) * (1 - Real.exp (-2 * x₀)))
          = (Real.exp (2 * H) * Real.exp (2 * H)) * (1 - Real.exp (-2 * x₀)) := by ring
        _ = Real.exp (4 * H) * (1 - Real.exp (-2 * x₀)) := by rw [ha]
        _ = Real.exp (4 * H) - Real.exp (4 * H) * Real.exp (-2 * x₀) := by ring
        _ = Real.exp (4 * H) - Real.exp (2 * (logMeasure A + logMeasure B)) := by rw [hb]
    rw [h1, mul_one] at hmul
    linarith
  have hH_nn : 0 ≤ H := (logMeasure_nonneg hA0).trans hlogA_le_H
  have hexp_mono : Real.exp (4 * H) - Real.exp (2 * H) ≤
      Real.exp (4 * Real.log rho) - Real.exp (2 * Real.log rho) := by
    have h1 : Real.exp (2 * H) ≤ Real.exp (2 * Real.log rho) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 ≤ Real.exp (2 * H) := Real.one_le_exp (by linarith)
    have hsq1 : Real.exp (4 * H) = Real.exp (2 * H) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : Real.exp (4 * Real.log rho) = Real.exp (2 * Real.log rho) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq1, hsq2]
    nlinarith
  have hlt_smyth : Real.exp (2 * (logMeasure A + logMeasure B)) < 449 / 258 :=
    hexp_prod.trans_lt (hexp_mono.trans_lt alt2_exp_bound)
  have hmA_nn : 0 ≤ logMeasure A := logMeasure_nonneg hA0
  have hmB_nn : 0 ≤ logMeasure B := logMeasure_nonneg hB0
  have hA_sq_lt : Real.exp (logMeasure A) ^ 2 < 449 / 258 := by
    have h1 : Real.exp (logMeasure A) ^ 2 ≤ Real.exp (2 * (logMeasure A + logMeasure B)) := by
      rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact h1.trans_lt hlt_smyth
  have hB_sq_lt : Real.exp (logMeasure B) ^ 2 < 449 / 258 := by
    have h1 : Real.exp (logMeasure B) ^ 2 ≤ Real.exp (2 * (logMeasure A + logMeasure B)) := by
      rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact h1.trans_lt hlt_smyth
  have hrecA : ∃ (εA : ℤ) (cA : Index m), (εA = 1 ∨ εA = -1) ∧
      FirstLimit.Sparse.invert A = AddMonoidAlgebra.single cA εA * A := by
    by_contra hnr
    push Not at hnr
    have hge := smyth_multivariate_sq hA0 hnr
    linarith
  have hrecB : ∃ (εB : ℤ) (cB : Index m), (εB = 1 ∨ εB = -1) ∧
      FirstLimit.Sparse.invert B = AddMonoidAlgebra.single cB εB * B := by
    by_contra hnr
    push Not at hnr
    have hge := smyth_multivariate_sq hB0 hnr
    linarith
  obtain ⟨εA, cA, hεA, hA_eq⟩ := hrecA
  obtain ⟨εB, cB, hεB, hB_eq⟩ := hrecB
  obtain ⟨hε_eq, hc_eq⟩ := reciprocal_params_agree hA0 hB0 hn hvert hεA hεB hA_eq hB_eq
  subst hε_eq; subst hc_eq
  have hmax_eq_half : ∀ y : Torus m,
      max ‖torusEval A y‖ ‖torusEval B y‖ =
        (‖torusEval (A + B) y‖ + ‖torusEval (A - B) y‖) / 2 := fun y => by
    have him : (torusEval A y * starRingEnd ℂ (torusEval B y)).im = 0 := by
      have hconjA : starRingEnd ℂ (torusEval A y) = (εA : ℂ) * charF cA y * torusEval A y := by
        rw [← torusEval_invert, hA_eq, Manuscript.D23.eval_mul, torusEval_single]
      have hconjB : starRingEnd ℂ (torusEval B y) = (εA : ℂ) * charF cA y * torusEval B y := by
        rw [← torusEval_invert, hB_eq, Manuscript.D23.eval_mul, torusEval_single]
      have hself : starRingEnd ℂ (torusEval A y * starRingEnd ℂ (torusEval B y)) =
          torusEval A y * starRingEnd ℂ (torusEval B y) := by
        rw [map_mul, Complex.conj_conj, hconjA, hconjB]; ring
      exact Complex.conj_eq_iff_im.mp hself
    have hadd : torusEval (A + B) y = torusEval A y + torusEval B y := by
      rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_add]
    have hsub : torusEval (A - B) y = torusEval A y - torusEval B y := by
      rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_sub]
    rw [hadd, hsub, norm_add_add_norm_sub_of_im_zero him]; ring
  have hAB_sub_ne : A - B ≠ 0 := sub_ne_zero.mpr hAB_ne
  obtain ⟨u, v_min, _, _, hvminA, hvminB, hcmin, hminA, hminB, _, _, _, _, _⟩ :=
    exists_common_exposed_vertices hA0 hB0 hn hvert
  have hA_vpm : A.coeff v_min = 1 ∨ A.coeff v_min = -1 :=
    vertex_coeff_pm_one hA0 ((hlogA_le_H.trans hH_le_rho).trans_lt hlog_rho_lt2) hvminA hminA
  have hApB_coeff : (A + B).coeff v_min = 2 * A.coeff v_min := by
    change A.coeff v_min + B.coeff v_min = 2 * A.coeff v_min; omega
  have hApB_vmin : v_min ∈ (A + B).coeff.support := by
    rw [Finsupp.mem_support_iff, hApB_coeff]
    rcases hA_vpm with h | h <;> omega
  have hApB_ne : A + B ≠ 0 := fun h0 => by rw [h0] at hApB_vmin; simp at hApB_vmin
  have hApB_strict : ∀ v ∈ (A + B).coeff.support, v ≠ v_min → dotW u v_min < dotW u v := by
    intro v hv hne
    have hv_union : v ∈ A.coeff.support ∨ v ∈ B.coeff.support := by
      rw [Finsupp.mem_support_iff] at hv
      by_contra hneither
      push Not at hneither
      have h1 : A.coeff v = 0 := Finsupp.notMem_support_iff.mp hneither.1
      have h2 : B.coeff v = 0 := Finsupp.notMem_support_iff.mp hneither.2
      exact hv (by change A.coeff v + B.coeff v = 0; omega)
    rcases hv_union with h | h
    · exact hminA v h hne
    · exact hminB v h hne
  have hlog2_le_ApB : Real.log 2 ≤ logMeasure (A + B) := by
    have hopen : IsOpen { w' : Fin m → ℝ | ∀ v ∈ (A + B).coeff.support, v ≠ v_min → dotW w' v_min < dotW w' v } := by
      have heq : { w' : Fin m → ℝ | ∀ v ∈ (A + B).coeff.support, v ≠ v_min → dotW w' v_min < dotW w' v } =
          ⋂ v ∈ (A + B).coeff.support.erase v_min, { w' : Fin m → ℝ | dotW w' v_min < dotW w' v } := by
        ext w'
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase]
        exact ⟨fun h v hv => h v hv.2 hv.1, fun h v hv hne => h v ⟨hne, hv⟩⟩
      rw [heq]
      exact isOpen_biInter_finset fun v _ => isOpen_lt (dotW_continuous v_min) (dotW_continuous v)
    have hdense : DenseRange (fun q : Fin m → ℚ => fun i : Fin m => (q i : ℝ)) := by
      have h : Set.range (fun q : Fin m → ℚ => fun i : Fin m => (q i : ℝ)) =
          Set.univ.pi (fun _ : Fin m => Set.range ((↑) : ℚ → ℝ)) := by
        ext x
        simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
        exact ⟨fun ⟨q, hq⟩ i => ⟨q i, congrFun hq i⟩, fun hx => by choose q hq using hx; exact ⟨q, funext hq⟩⟩
      rw [DenseRange, h]
      exact dense_pi Set.univ fun _ _ => Rat.denseRange_cast
    obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen ⟨u, hApB_strict⟩
    let Dq : ℕ := ∏ i : Fin m, (q i).den
    have hDq_pos : (0 : ℝ) < (Dq : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ => (q i).pos
    let wZ : Fin m → ℤ := fun i => (q i).num * ((Dq / (q i).den : ℕ) : ℤ)
    have hwZ_eq : ∀ i, (wZ i : ℝ) = (Dq : ℝ) * (q i : ℝ) := fun i => by
      dsimp only [wZ]
      have hdvd : (q i).den ∣ Dq := Finset.dvd_prod_of_mem _ (mem_univ i)
      have hmul : ((Dq / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (Dq : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := by
        exact_mod_cast (Rat.num_div_den (q i)).symm
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
      push_cast; rw [hrat]; field_simp [hden_ne]
      calc ((q i).num : ℝ) * ((Dq / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ)
          = ((q i).num : ℝ) * (((Dq / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ)) := by ring
        _ = ((q i).num : ℝ) * (Dq : ℝ) := by rw [hmul]
    have hwZ_str : ∀ v ∈ (A + B).coeff.support, v ≠ v_min → proj wZ v_min < proj wZ v := fun v hv hne => by
      have hlt := mul_lt_mul_of_pos_left (hq v hv hne) hDq_pos
      have hcast : ∀ x : Index m, (Dq : ℝ) * dotW (fun i => (q i : ℝ)) x = (proj wZ x : ℝ) := fun x => by
        simp only [dotW, proj, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← hwZ_eq i, mul_comm]
      rw [hcast v_min, hcast v] at hlt
      exact_mod_cast hlt
    have hle := vertex_coeff_log_le hApB_ne hApB_vmin hwZ_str
    have habs2 : |((A + B).coeff v_min : ℝ)| = 2 := by
      rw [hApB_coeff]; rcases hA_vpm with h | h <;> rw [h] <;> norm_num
    rwa [habs2] at hle
  have hApB_int := (log_integrable hApB_ne).1
  have hApB_ae := (log_integrable hApB_ne).2
  have hAmB_int := (log_integrable hAB_sub_ne).1
  have hAmB_ae := (log_integrable hAB_sub_ne).2
  have h3H : 3 * Real.log (3 / 2) + 2 * (logMeasure (A + B) - Real.log 2) + logMeasure (A - B) ≤ 3 * H := by
    have hpt : ∀ᵐ y : Torus m,
        3 * Real.log (3 / 2) + 2 * (Real.log ‖torusEval (A + B) y‖ - Real.log 2) +
          Real.log ‖torusEval (A - B) y‖ ≤
        3 * Real.log (max ‖torusEval A y‖ ‖torusEval B y‖) := by
      filter_upwards [hApB_ae, hAmB_ae] with y hy1 hy2
      rw [hmax_eq_half y]
      exact log_half_sum_ge (norm_pos_iff.mpr (norm_ne_zero_iff.mp hy1))
        (norm_pos_iff.mpr (norm_ne_zero_iff.mp hy2))
    have hk1 : Integrable (fun y : Torus m => Real.log ‖torusEval (A + B) y‖ - Real.log 2) volume :=
      hApB_int.sub (integrable_const _)
    have hk2 : Integrable (fun y : Torus m => 2 * (Real.log ‖torusEval (A + B) y‖ - Real.log 2)) volume :=
      hk1.const_mul 2
    have hk3 : Integrable (fun y : Torus m =>
        3 * Real.log (3 / 2) + 2 * (Real.log ‖torusEval (A + B) y‖ - Real.log 2)) volume :=
      (integrable_const _).add hk2
    have hint_lhs : Integrable (fun y : Torus m =>
        3 * Real.log (3 / 2) + 2 * (Real.log ‖torusEval (A + B) y‖ - Real.log 2) +
          Real.log ‖torusEval (A - B) y‖) volume := hk3.add hAmB_int
    have hmono := integral_mono_ae hint_lhs (hmax_int.const_mul 3) hpt
    rw [integral_add hk3 hAmB_int, integral_add (integrable_const _) hk2,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hApB_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul] at hmono
    exact hmono
  have hAmB_nn : 0 ≤ logMeasure (A - B) := logMeasure_nonneg hAB_sub_ne
  have h32_le_H : Real.log (3 / 2) ≤ H := by linarith
  linarith [log_rho_lt_log_three_halves]

/-- Pointwise fiber bound for Subcase 2b from `blaschke_pair` + `wiener_coeff_bound`. -/
private lemma alt2_fiber_bound {P Q : Polynomial ℂ} {j : ℕ} (hj : 1 ≤ j)
    (hP0 : P.coeff 0 ≠ 0) (hnorm0 : ‖P.coeff 0‖ = ‖Q.coeff 0‖)
    (heq : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖P.eval z‖)
    (hzero : ∀ k < j, Q.coeff 0 * P.coeff k - P.coeff 0 * Q.coeff k = 0)
    (hTpos : 0 < ‖Q.coeff 0 * P.coeff j - P.coeff 0 * Q.coeff j‖) :
    0 < Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖ ∧
    ‖Q.coeff 0 * P.coeff j - P.coeff 0 * Q.coeff j‖ ≤
      4 * ‖P.coeff 0‖ * P.mahlerMeasure * (Real.log P.mahlerMeasure - Real.log ‖P.coeff 0‖) := by
  have hP_ne : P ≠ 0 := fun h => hP0 (by rw [h, Polynomial.coeff_zero])
  obtain ⟨f, g, hf_sum, hg_sum, hWf, hWg, hf0, hg0, hf_norm, hg_norm, _, _⟩ :=
    blaschke_pair hP_ne heq
  set W := reflectPoly P
  set aC := P.coeff 0
  set bC := Q.coeff 0
  have hM_pos : 0 < P.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hP_ne
  have hW0_ne : W.eval 0 ≠ 0 := reflectPoly_eval_zero_ne_zero hP_ne
  have hW_c0 : polySeq W 0 ≠ 0 := by simpa [polySeq, Polynomial.coeff_zero_eq_eval_zero] using hW0_ne
  have hlin_cprod : ∀ n, cprod (polySeq W) (fun k => bC * f k - aC * g k) n =
      W.eval 0 * (bC * P.coeff n - aC * Q.coeff n) := fun n => by
    unfold cprod
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        polySeq W k * (bC * f (n - k) - aC * g (n - k)) =
          bC * (polySeq W k * f (n - k)) - aC * (polySeq W k * g (n - k)) := fun k _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hf_eq := congrFun hWf n
    have hg_eq := congrFun hWg n
    change bC * cprod (polySeq W) f n - aC * cprod (polySeq W) g n = _
    rw [hf_eq, hg_eq]
    simp only [polySeq, Polynomial.coeff_C_mul]
    ring
  have hfg_zero : ∀ k < j, bC * f k - aC * g k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkj
      have hck := hlin_cprod k
      rw [hzero k hkj, mul_zero] at hck
      unfold cprod at hck
      rw [Finset.sum_eq_single 0] at hck
      · simp only [Nat.sub_zero] at hck
        exact (mul_eq_zero.mp hck).resolve_left hW_c0
      · intro r hr hr0
        have hlt : k - r < k := by rw [Finset.mem_range] at hr; omega
        dsimp only
        rw [ih (k - r) hlt (lt_trans hlt hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
  have hfj_eq : bC * f j - aC * g j = bC * P.coeff j - aC * Q.coeff j := by
    have hcj := hlin_cprod j
    unfold cprod at hcj
    rw [Finset.sum_eq_single 0] at hcj
    · simp only [Nat.sub_zero] at hcj
      have hW0' : polySeq W 0 = W.eval 0 := by simp [polySeq, Polynomial.coeff_zero_eq_eval_zero]
      rw [hW0'] at hcj
      exact mul_left_cancel₀ hW0_ne hcj
    · intro r hr hr0
      have hlt : j - r < j := by rw [Finset.mem_range] at hr; omega
      dsimp only
      rw [hfg_zero (j - r) hlt, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
  have hfj_bd : ‖f j‖ ≤ P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure := by
    have h := wiener_coeff_bound hf_sum hM_pos (fun z hz => (hf_norm z hz).le) hj
    rwa [hf0, ← Polynomial.coeff_zero_eq_eval_zero] at h
  have hgj_bd : ‖g j‖ ≤ P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure := by
    have h := wiener_coeff_bound hg_sum hM_pos (fun z hz => (hg_norm z hz).le) hj
    rwa [hg0, ← Polynomial.coeff_zero_eq_eval_zero, ← hnorm0] at h
  have hT_le1 : ‖bC * P.coeff j - aC * Q.coeff j‖ ≤
      2 * ‖aC‖ * (P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure) := by
    rw [← hfj_eq]
    calc ‖bC * f j - aC * g j‖
        ≤ ‖bC * f j‖ + ‖aC * g j‖ := norm_sub_le _ _
      _ = ‖aC‖ * ‖f j‖ + ‖aC‖ * ‖g j‖ := by rw [norm_mul, norm_mul, hnorm0]
      _ ≤ ‖aC‖ * (P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure) +
          ‖aC‖ * (P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure) :=
        add_le_add (mul_le_mul_of_nonneg_left hfj_bd (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hgj_bd (norm_nonneg _))
      _ = 2 * ‖aC‖ * (P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure) := by ring
  set u := Real.log P.mahlerMeasure - Real.log ‖aC‖
  have hposA : 0 < ‖aC‖ := norm_pos_iff.mpr hP0
  have h1m_le : P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure ≤ P.mahlerMeasure * (2 * u) := by
    have hM_eq : Real.exp (Real.log P.mahlerMeasure) = P.mahlerMeasure := Real.exp_log hM_pos
    have hfrac : ‖aC‖ ^ 2 / P.mahlerMeasure = P.mahlerMeasure * Real.exp (-2 * u) := by
      have ha2 : ‖aC‖ ^ 2 = Real.exp (2 * Real.log ‖aC‖) := by
        rw [show 2 * Real.log ‖aC‖ = Real.log (‖aC‖ ^ 2) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by positivity)]
      conv_lhs => rw [← hM_eq, ha2]
      conv_rhs => rw [← hM_eq]
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1; dsimp only [u]; ring
    rw [hfrac]
    have hexp_ge : 1 - 2 * u ≤ Real.exp (-2 * u) := by linarith [Real.add_one_le_exp (-2 * u)]
    nlinarith [hM_pos]
  have hT_le2 : ‖bC * P.coeff j - aC * Q.coeff j‖ ≤ 4 * ‖aC‖ * P.mahlerMeasure * u := by
    calc ‖bC * P.coeff j - aC * Q.coeff j‖
        ≤ 2 * ‖aC‖ * (P.mahlerMeasure - ‖aC‖ ^ 2 / P.mahlerMeasure) := hT_le1
      _ ≤ 2 * ‖aC‖ * (P.mahlerMeasure * (2 * u)) := mul_le_mul_of_nonneg_left h1m_le (by positivity)
      _ = 4 * ‖aC‖ * P.mahlerMeasure * u := by ring
  have hu_pos : 0 < u := by
    by_contra hle; push Not at hle
    have : 4 * ‖aC‖ * P.mahlerMeasure * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  exact ⟨hu_pos, hT_le2⟩

/-- Subcase 2b of `exclude_alt2`: `A * invert A = B * invert B`. -/
private lemma exclude_alt2_equal_mod {m : ℕ} {F G : Laurent (Index (m + 1))}
    (hF0 : F ≠ 0) (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖)
    (hcop : IsRelPrime F G) (hdim : newtonDim F = m + 1)
    (hlog : logMeasure F ≤ Real.log rho)
    (hA0 : layer F 0 ≠ 0) (hB0 : layer G 0 ≠ 0) (hAB_ne : layer F 0 ≠ layer G 0)
    {n_tail : Index m} (hn : n_tail ≠ 0)
    (hvert : ∀ u : Fin m → ℝ, dotW u n_tail ≠ 0 →
      facePoly u (layer F 0) = facePoly u (layer G 0))
    (hmod : layer F 0 * FirstLimit.Sparse.invert (layer F 0) =
      layer G 0 * FirstLimit.Sparse.invert (layer G 0)) :
    False := by
  classical
  set A := layer F 0
  set B := layer G 0
  obtain ⟨hℓ_int, hF_fub⟩ := logMeasure_eq_integral_fiberLog hF0 hF_nn
  have hA_int := (log_integrable hA0).1
  have hA_ae := (log_integrable hA0).2
  have hlogA_le : ∀ᵐ y : Torus m, Real.log ‖torusEval A y‖ ≤ fiberLog F y := by
    filter_upwards [hA_ae] with y hy
    have hpos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hy)
    have hJ : ‖torusEval A y‖ ≤ (fiberPoly F y).mahlerMeasure := by
      rw [← fiberPoly_coeff hF_nn y 0]
      simpa using Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (fiberPoly F y)
    exact Real.log_le_log hpos hJ
  have hnorm_AB : ∀ y : Torus m, ‖torusEval A y‖ = ‖torusEval B y‖ := fun y => by
    have heq := congrArg (fun R : Laurent (Index m) => (torusEval R y).re) hmod
    rw [Manuscript.D23.eval_mul, Manuscript.D23.eval_mul, torusEval_invert, torusEval_invert,
      Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at heq
    nlinarith [norm_nonneg (torusEval A y), norm_nonneg (torusEval B y)]
  have hm_eq : logMeasure A = logMeasure B := by
    unfold logMeasure; congr 1; funext y; rw [hnorm_AB y]
  set H : ℝ := logMeasure A
  have hH_le_F : H ≤ logMeasure F := by
    rw [hF_fub]; exact integral_mono_ae hA_int hℓ_int hlogA_le
  have hH_le_rho : H ≤ Real.log rho := hH_le_F.trans hlog
  -- At least one of `A, B` is nonreciprocal, so `277 / 1000 < H`.
  have hH_gt : (277 : ℝ) / 1000 < H := by
    by_cases hA_nr : ∀ (ε : ℤ) (v : Index m), (ε = 1 ∨ ε = -1) →
        FirstLimit.Sparse.invert A ≠ AddMonoidAlgebra.single v ε * A
    · exact smyth_multivariate_log hA0 hA_nr
    · push Not at hA_nr
      obtain ⟨εA, cA, hεA, hA_eq⟩ := hA_nr
      by_cases hB_nr : ∀ (ε : ℤ) (v : Index m), (ε = 1 ∨ ε = -1) →
          FirstLimit.Sparse.invert B ≠ AddMonoidAlgebra.single v ε * B
      · rw [hm_eq]; exact smyth_multivariate_log hB0 hB_nr
      · exfalso
        push Not at hB_nr
        obtain ⟨εB, cB, hεB, hB_eq⟩ := hB_nr
        obtain ⟨hε_eq, hc_eq⟩ := reciprocal_params_agree hA0 hB0 hn hvert hεA hεB hA_eq hB_eq
        subst hε_eq; subst hc_eq
        have hsq : AddMonoidAlgebra.single cA εA * (A * A) = AddMonoidAlgebra.single cA εA * (B * B) := by
          calc AddMonoidAlgebra.single cA εA * (A * A)
              = A * (AddMonoidAlgebra.single cA εA * A) := by ring
            _ = A * FirstLimit.Sparse.invert A := by rw [← hA_eq]
            _ = B * FirstLimit.Sparse.invert B := hmod
            _ = B * (AddMonoidAlgebra.single cA εA * B) := by rw [hB_eq]
            _ = AddMonoidAlgebra.single cA εA * (B * B) := by ring
        have hu_ne : (AddMonoidAlgebra.single cA εA : Laurent (Index m)) ≠ 0 := by
          intro h0
          have hc := congrArg (fun R : Laurent (Index m) => R.coeff cA) h0
          simp [AddMonoidAlgebra.coeff_single] at hc
          rcases hεA with h | h <;> omega
        have hA2B2 : (A - B) * (A + B) = 0 := by
          have := mul_left_cancel₀ hu_ne hsq
          calc (A - B) * (A + B) = A * A - B * B := by ring
            _ = 0 := sub_eq_zero.mpr this
        rcases mul_eq_zero.mp hA2B2 with h1 | h2
        · exact hAB_ne (sub_eq_zero.mp h1)
        · have hB_neg : B = -A := eq_neg_of_add_eq_zero_right h2
          obtain ⟨_, v_min, _, _, hvminA, _, hcmin, _, _, _, _, _, _, _⟩ :=
            exists_common_exposed_vertices hA0 hB0 hn hvert
          have hneg : B.coeff v_min = -A.coeff v_min := by rw [hB_neg]; rfl
          have h0 : A.coeff v_min = 0 := by omega
          exact Finsupp.mem_support_iff.mp hvminA h0
  -- Construct `T_poly := liftY B * F - liftY A * G ≠ 0` and find first nonzero layer `j ≥ 1`.
  let T_poly : Laurent (Index (m + 1)) := liftY B * F - liftY A * G
  have hT_ne : T_poly ≠ 0 := by
    intro hT0
    have heq : liftY B * F = liftY A * G := sub_eq_zero.mp hT0
    have hdvd : F ∣ liftY A := by
      let lexEquiv : Index (m + 1) ≃+ (Fin (m + 1) → ℤ) :=
        { toFun := ofLex, invFun := toLex, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl }
      let eqv := AddMonoidAlgebra.domCongr ℤ ℤ lexEquiv
      let _ : UniqueFactorizationMonoid (Laurent (Index (m + 1))) :=
        eqv.symm.toMulEquiv.uniqueFactorizationMonoid (FirstLimit.Sparse.laurent_ufd (Fin (m + 1)))
      have h1 : F ∣ G * liftY A := ⟨liftY B, by rw [mul_comm G, ← heq, mul_comm]⟩
      exact hcop.dvd_of_dvd_mul_left h1
    obtain ⟨R, hR⟩ := hdvd
    have hR0 : R ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hR
      apply hA0; ext u
      have hc := congrArg (fun S : Laurent (Index (m + 1)) => S.coeff (consIdx 0 u)) hR
      rw [liftY_coeff, headIdx_consIdx, tailIdx_consIdx, ite_eq_left rfl] at hc
      exact hc
    have hex_pos : ∃ v ∈ F.coeff.support, 0 < headIdx v := by
      by_contra hall
      push Not at hall
      have hall0 : ∀ v ∈ F.coeff.support, headIdx v = 0 := fun v hv =>
        le_antisymm (hall v hv) (hF_nn v hv)
      let H0 : Submodule ℚ (Fin (m + 1) → ℚ) :=
        LinearMap.ker (LinearMap.proj (0 : Fin (m + 1)))
      have hsub : diffSpace F ≤ H0 := by
        rw [diffSpace, Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        change (ofLex u 0 : ℚ) - (ofLex v 0 : ℚ) = 0
        rw [show ofLex u 0 = headIdx u from rfl, show ofLex v 0 = headIdx v from rfl,
          hall0 u hu, hall0 v hv]; simp
      have hfin_H0 : Module.finrank ℚ H0 < m + 1 := by
        have hne_top : H0 ≠ ⊤ := by
          intro htop
          have hmem : (Pi.single (0 : Fin (m + 1)) (1 : ℚ)) ∈ H0 := by rw [htop]; trivial
          change (Pi.single (0 : Fin (m + 1)) (1 : ℚ) : Fin (m + 1) → ℚ) 0 = 0 at hmem
          simp at hmem
        have hlt := Submodule.finrank_lt hne_top
        rwa [Module.finrank_pi, Fintype.card_fin] at hlt
      have hle := Submodule.finrank_mono hsub
      have hdim' : Module.finrank ℚ (diffSpace F) = m + 1 := hdim
      omega
    have hFs : F.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h => hF0 (AddMonoidAlgebra.ext h))
    have hRs : R.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h => hR0 (AddMonoidAlgebra.ext h))
    let fmin := F.coeff.support.min' hFs
    let fmax := F.coeff.support.max' hFs
    let rmin := R.coeff.support.min' hRs
    let rmax := R.coeff.support.max' hRs
    have hmin_supp : fmin + rmin ∈ (F * R).coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      rw [Finset.sum_eq_single fmin]
      · rw [Finsupp.sum, Finset.sum_eq_single rmin]
        · rw [ite_eq_left rfl]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
            (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
        · intro b hb hne
          have hlt : fmin + rmin < fmin + b :=
            add_lt_add_of_le_of_lt le_rfl (lt_of_le_of_ne (Finset.min'_le _ b hb) hne.symm)
          exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne'
        · intro h; exact absurd (Finset.min'_mem _ _) h
      · intro a ha hne
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hlt : fmin + rmin < a + b :=
          add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.min'_le _ a ha) hne.symm) (Finset.min'_le _ b hb)
        exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne'
      · intro h; exact absurd (Finset.min'_mem _ _) h
    have hmax_supp : fmax + rmax ∈ (F * R).coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      rw [Finset.sum_eq_single fmax]
      · rw [Finsupp.sum, Finset.sum_eq_single rmax]
        · rw [ite_eq_left rfl]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))
            (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))
        · intro b hb hne
          have hlt : fmax + b < fmax + rmax :=
            add_lt_add_of_le_of_lt le_rfl (lt_of_le_of_ne (Finset.le_max' _ b hb) hne)
          exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne
        · intro h; exact absurd (Finset.max'_mem _ _) h
      · intro a ha hne
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hlt : a + b < fmax + rmax :=
          add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.le_max' _ a ha) hne) (Finset.le_max' _ b hb)
        exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne
      · intro h; exact absurd (Finset.max'_mem _ _) h
    have hhead_zero : ∀ v ∈ (F * R).coeff.support, headIdx v = 0 := fun v hv => by
      rw [← hR, Finsupp.mem_support_iff, liftY_coeff] at hv
      by_contra hne
      exact hv (ite_eq_right_iff.mpr fun h => absurd h hne)
    have hfmin0 : headIdx fmin = 0 := by
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr (fun h => hA0 (AddMonoidAlgebra.ext h))
      have hmem : consIdx 0 u ∈ F.coeff.support := by
        rw [Finsupp.mem_support_iff]; rw [Finsupp.mem_support_iff, layer_coeff] at hu; exact hu
      have hle : fmin ≤ consIdx 0 u := Finset.min'_le _ _ hmem
      have hhead_le : headIdx fmin ≤ headIdx (consIdx 0 u) := by
        rcases eq_or_lt_of_le hle with heq | ⟨k, hlt, hk⟩
        · rw [heq]
        · by_cases hk0 : k = 0
          · subst hk0; exact hk.le
          · have := hlt 0 (Fin.pos_of_ne_zero hk0); exact this.le
      rw [headIdx_consIdx] at hhead_le
      exact le_antisymm hhead_le (hF_nn fmin (Finset.min'_mem _ _))
    have hfmax_pos : 0 < headIdx fmax := by
      obtain ⟨v, hv, hvpos⟩ := hex_pos
      have hle : v ≤ fmax := Finset.le_max' _ v hv
      have hhead_le : headIdx v ≤ headIdx fmax := by
        rcases eq_or_lt_of_le hle with rfl | ⟨k, hlt, hk⟩
        · exact le_rfl
        · by_cases hk0 : k = 0
          · subst hk0; exact hk.le
          · have := hlt 0 (Fin.pos_of_ne_zero hk0); exact this.le
      omega
    have hr_le : headIdx rmin ≤ headIdx rmax := by
      have hle : rmin ≤ rmax := Finset.min'_le _ rmax (Finset.max'_mem _ _)
      rcases eq_or_lt_of_le hle with heq | ⟨k, hlt, hk⟩
      · rw [heq]
      · by_cases hk0 : k = 0
        · subst hk0; exact hk.le
        · have := hlt 0 (Fin.pos_of_ne_zero hk0); exact this.le
    have h1 := hhead_zero _ hmin_supp
    have h2 := hhead_zero _ hmax_supp
    rw [headIdx_add] at h1 h2
    omega
  have hT_nn : ∀ v ∈ T_poly.coeff.support, 0 ≤ headIdx v := by
    intro v hv
    by_contra hlt
    push Not at hlt
    have h1 : (liftY B * F).coeff v = 0 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have ha0 : headIdx a = 0 := by
        rw [Finsupp.mem_support_iff, liftY_coeff] at ha
        by_contra hne; exact ha (ite_eq_right_iff.mpr fun h => absurd h hne)
      have hb0 : 0 ≤ headIdx b := hF_nn b hb
      refine ite_eq_right_iff.mpr fun hab => ?_
      have := congrArg headIdx hab; rw [headIdx_add, ha0, zero_add] at this; omega
    have h2 : (liftY A * G).coeff v = 0 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have ha0 : headIdx a = 0 := by
        rw [Finsupp.mem_support_iff, liftY_coeff] at ha
        by_contra hne; exact ha (ite_eq_right_iff.mpr fun h => absurd h hne)
      have hb0 : 0 ≤ headIdx b := hG_nn b hb
      refine ite_eq_right_iff.mpr fun hab => ?_
      have := congrArg headIdx hab; rw [headIdx_add, ha0, zero_add] at this; omega
    exact Finsupp.mem_support_iff.mp hv (by change (liftY B * F).coeff v - (liftY A * G).coeff v = 0; omega)
  have hT_layer0 : layer T_poly 0 = 0 := by
    rw [show T_poly = liftY B * F - liftY A * G from rfl, layer_sub, layer_liftY_mul,
      layer_liftY_mul, mul_comm B A, sub_self]
  have hex_j : ∃ k : ℕ, layer T_poly k ≠ 0 := by
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr (fun h => hT_ne (AddMonoidAlgebra.ext h))
    refine ⟨(headIdx v).toNat, fun h0 => ?_⟩
    have hc := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx v)) h0
    rw [layer_coeff, Int.toNat_of_nonneg (hT_nn v hv), consIdx_head_tail] at hc
    exact Finsupp.mem_support_iff.mp hv hc
  let j : ℕ := Nat.find hex_j
  have hj_ne : layer T_poly j ≠ 0 := Nat.find_spec hex_j
  have hj_min : ∀ k < j, layer T_poly k = 0 := fun k hk => of_not_not (Nat.find_min hex_j hk)
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    exact hj_ne (hj_eq ▸ hT_layer0)
  set T := layer T_poly j
  have hT_int := (log_integrable hj_ne).1
  have hT_ae := (log_integrable hj_ne).2
  let ufn : Torus m → ℝ := fun y => fiberLog F y - Real.log ‖torusEval A y‖
  have hufn_int : Integrable ufn volume := hℓ_int.sub hA_int
  have hpt_T : ∀ᵐ y : Torus m,
      0 < ufn y ∧
      ‖torusEval T y‖ ≤ 4 * ‖torusEval A y‖ * Real.exp (fiberLog F y) * ufn y := by
    filter_upwards [hA_ae, hT_ae] with y hyA hyT
    have hP0 : (fiberPoly F y).coeff 0 ≠ 0 := by
      rw [fiberPoly_coeff hF_nn y 0]; exact norm_ne_zero_iff.mp hyA
    have hnorm0 : ‖(fiberPoly F y).coeff 0‖ = ‖(fiberPoly G y).coeff 0‖ := by
      rw [fiberPoly_coeff hF_nn y 0, fiberPoly_coeff hG_nn y 0]; exact hnorm_AB y
    have hcomb_coeff : ∀ k, (fiberPoly G y).coeff 0 * (fiberPoly F y).coeff k -
        (fiberPoly F y).coeff 0 * (fiberPoly G y).coeff k = torusEval (layer T_poly k) y := fun k => by
      rw [fiberPoly_coeff hF_nn y 0, fiberPoly_coeff hG_nn y 0,
        fiberPoly_coeff hF_nn y k, fiberPoly_coeff hG_nn y k,
        show T_poly = liftY B * F - liftY A * G from rfl, layer_sub, layer_liftY_mul,
        layer_liftY_mul]
      have hsub : torusEval (B * layer F k - A * layer G k) y =
          torusEval (B * layer F k) y - torusEval (A * layer G k) y := by
        rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_sub]
      rw [hsub, Manuscript.D23.eval_mul, Manuscript.D23.eval_mul]
    have hzero : ∀ k < j, (fiberPoly G y).coeff 0 * (fiberPoly F y).coeff k -
        (fiberPoly F y).coeff 0 * (fiberPoly G y).coeff k = 0 := fun k hk => by
      rw [hcomb_coeff k, hj_min k hk]; rfl
    have hTpos : 0 < ‖(fiberPoly G y).coeff 0 * (fiberPoly F y).coeff j -
        (fiberPoly F y).coeff 0 * (fiberPoly G y).coeff j‖ := by
      rw [hcomb_coeff j]; exact norm_pos_iff.mpr (norm_ne_zero_iff.mp hyT)
    have hGF_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖(fiberPoly G y).eval z‖ = ‖(fiberPoly F y).eval z‖ :=
      fun z hz => (fiberPoly_eval_norm_eq hF_nn hG_nn hnorm_eq y hz).symm
    obtain ⟨hu_pos, hbd⟩ := alt2_fiber_bound hj_pos hP0 hnorm0 hGF_norm hzero hTpos
    have hFy_ne : fiberPoly F y ≠ 0 := fun h => hP0 (by rw [h, Polynomial.coeff_zero])
    have hM_eq : Real.exp (fiberLog F y) = (fiberPoly F y).mahlerMeasure :=
      Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hFy_ne)
    rw [fiberPoly_coeff hF_nn y 0, ← hM_eq, Real.log_exp] at hu_pos
    rw [hcomb_coeff j, fiberPoly_coeff hF_nn y 0, ← hM_eq, Real.log_exp] at hbd
    exact ⟨hu_pos, hbd⟩
  set u₀ : ℝ := logMeasure F - H
  have hu₀_eq : (∫ y : Torus m, ufn y) = u₀ := by
    dsimp only [ufn, u₀]
    rw [integral_sub hℓ_int hA_int, ← hF_fub]
    rfl
  have hu₀_pos : 0 < u₀ := by
    rw [← hu₀_eq]
    by_contra hle
    push Not at hle
    have h0 : ∫ y : Torus m, ufn y = 0 :=
      le_antisymm hle (integral_nonneg_of_ae (hpt_T.mono fun _ h => h.1.le))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpt_T.mono fun _ h => h.1.le) hufn_int).mp h0
    obtain ⟨y, hy1, hy2⟩ := (hpt_T.and hae0).exists
    exact hy1.1.ne' hy2
  have hlogT_le : ∀ᵐ y : Torus m,
      Real.log ‖torusEval T y‖ ≤
        Real.log 4 + Real.log ‖torusEval A y‖ + fiberLog F y +
        (Real.log u₀ + (ufn y - u₀) / u₀) := by
    filter_upwards [hA_ae, hT_ae, hpt_T] with y hyA hyT ⟨huy, hTbd⟩
    have hposA : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
    have hposT : 0 < ‖torusEval T y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyT)
    have h1 := Real.log_le_log hposT hTbd
    rw [Real.log_mul (by positivity) huy.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) hposA.ne', Real.log_exp] at h1
    have hlog_u : Real.log (ufn y) ≤ Real.log u₀ + (ufn y - u₀) / u₀ := by
      have h2 := Real.log_le_sub_one_of_pos (div_pos huy hu₀_pos)
      rw [Real.log_div huy.ne' hu₀_pos.ne'] at h2
      have h3 : ufn y / u₀ - 1 = (ufn y - u₀) / u₀ := by field_simp [hu₀_pos.ne']
      linarith
    linarith
  have hj1 : Integrable (fun y : Torus m => Real.log 4 + Real.log ‖torusEval A y‖) volume :=
    (integrable_const _).add hA_int
  have hj2 : Integrable (fun y : Torus m => Real.log 4 + Real.log ‖torusEval A y‖ + fiberLog F y) volume :=
    hj1.add hℓ_int
  have hj3 : Integrable (fun y : Torus m => (ufn y - u₀) / u₀) volume :=
    (hufn_int.sub (integrable_const _)).div_const u₀
  have hj4 : Integrable (fun y : Torus m => Real.log u₀ + (ufn y - u₀) / u₀) volume :=
    (integrable_const _).add hj3
  have hrhs_int : Integrable (fun y : Torus m =>
      Real.log 4 + Real.log ‖torusEval A y‖ + fiberLog F y +
      (Real.log u₀ + (ufn y - u₀) / u₀)) volume := hj2.add hj4
  have hint_T := integral_mono_ae hT_int hrhs_int hlogT_le
  rw [integral_add hj2 hj4, integral_add hj1 hℓ_int, integral_add (integrable_const _) hA_int,
    integral_add (integrable_const _) hj3,
    integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
    integral_div, integral_sub hufn_int (integrable_const _), integral_const, probReal_univ,
    one_smul, hu₀_eq, sub_self, zero_div, add_zero, ← hF_fub] at hint_T
  change logMeasure T ≤ Real.log 4 + logMeasure A + logMeasure F + Real.log u₀ at hint_T
  have hT_nn : 0 ≤ logMeasure T := logMeasure_nonneg hj_ne
  have h0_le : 0 ≤ Real.log 4 + H + logMeasure F + Real.log u₀ := hT_nn.trans hint_T
  have hexp_ge : 1 ≤ 4 * Real.exp (H + logMeasure F) * u₀ := by
    have he := Real.exp_le_exp.mpr h0_le
    rw [Real.exp_zero, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
      Real.exp_log hu₀_pos] at he
    rw [Real.exp_add]
    linarith
  have hupper : 4 * Real.exp (H + logMeasure F) * u₀ < 1 := by
    have he1 : Real.exp (H + logMeasure F) ≤ Real.exp (2 * Real.log rho) :=
      Real.exp_le_exp.mpr (by linarith)
    have hu1 : u₀ < Real.log rho - 277 / 1000 := by dsimp only [u₀]; linarith
    have hmul : 4 * Real.exp (H + logMeasure F) * u₀ <
        4 * Real.exp (2 * Real.log rho) * (Real.log rho - 277 / 1000) := by
      have hpos_e : 0 < 4 * Real.exp (H + logMeasure F) := by positivity
      calc 4 * Real.exp (H + logMeasure F) * u₀
          < 4 * Real.exp (H + logMeasure F) * (Real.log rho - 277 / 1000) :=
            mul_lt_mul_of_pos_left hu1 hpos_e
        _ ≤ 4 * Real.exp (2 * Real.log rho) * (Real.log rho - 277 / 1000) := by
            have : 0 ≤ Real.log rho - 277 / 1000 := by linarith
            nlinarith
    exact hmul.trans alt2_linear_bound
  linarith

/-- Excluding Alternative 2 (`First_Limit.tex`, Section 2.2):
no full-rank coprime pair `(F, G)` with `‖F‖ = ‖G‖` on `Torus (m + 1)`, `logMeasure F ≤ Real.log rho`,
nonnegative `t`-degrees, distinct nonzero `0`-th layers `A ≠ B`, and matching exposed faces away from
`dotW u n_tail = 0` can exist. -/
theorem exclude_alt2 {m : ℕ} {F G : Laurent (Index (m + 1))}
    (hF0 : F ≠ 0) (hF_nn : ∀ v ∈ F.coeff.support, 0 ≤ headIdx v)
    (hG_nn : ∀ v ∈ G.coeff.support, 0 ≤ headIdx v)
    (hnorm_eq : ∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖)
    (hcop : IsRelPrime F G) (hdim : newtonDim F = m + 1)
    (hlog : logMeasure F ≤ Real.log rho)
    (hA0 : layer F 0 ≠ 0) (hB0 : layer G 0 ≠ 0) (hAB_ne : layer F 0 ≠ layer G 0)
    {n_tail : Index m} (hn : n_tail ≠ 0)
    (hvert : ∀ u : Fin m → ℝ, dotW u n_tail ≠ 0 →
      facePoly u (layer F 0) = facePoly u (layer G 0)) :
    False := by
  by_cases hmod : layer F 0 * FirstLimit.Sparse.invert (layer F 0) ≠
      layer G 0 * FirstLimit.Sparse.invert (layer G 0)
  · set A := layer F 0
    set B := layer G 0
    obtain ⟨hℓ_int, hF_fub⟩ := logMeasure_eq_integral_fiberLog hF0 hF_nn
    have hA_int := (log_integrable hA0).1
    have hB_int := (log_integrable hB0).1
    have hA_ae := (log_integrable hA0).2
    have hB_ae := (log_integrable hB0).2
    have hlogA_le : ∀ᵐ y : Torus m, Real.log ‖torusEval A y‖ ≤ fiberLog F y := by
      filter_upwards [hA_ae] with y hy
      have hpos : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hy)
      have hJ : ‖torusEval A y‖ ≤ (fiberPoly F y).mahlerMeasure := by
        rw [← fiberPoly_coeff hF_nn y 0]
        simpa using Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (fiberPoly F y)
      exact Real.log_le_log hpos hJ
    have hfiberLog_eq : ∀ y : Torus m, fiberLog F y = fiberLog G y := fun y => by
      unfold fiberLog
      rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
        ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
        Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def,
        circleAverage_eq_unitCircle', circleAverage_eq_unitCircle']
      exact congrArg (fun f : UnitAddCircle → ℝ => ∫ t : UnitAddCircle, f t) (funext fun t => by
        rw [fiberPoly_eval hF_nn y t, fiberPoly_eval hG_nn y t, hnorm_eq (Fin.cons t y)])
    have hlogB_le : ∀ᵐ y : Torus m, Real.log ‖torusEval B y‖ ≤ fiberLog F y := by
      filter_upwards [hB_ae] with y hy
      rw [hfiberLog_eq y]
      have hpos : 0 < ‖torusEval B y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hy)
      have hJ : ‖torusEval B y‖ ≤ (fiberPoly G y).mahlerMeasure := by
        rw [← fiberPoly_coeff hG_nn y 0]
        simpa using Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (fiberPoly G y)
      exact Real.log_le_log hpos hJ
    have hmax_int : Integrable (fun y : Torus m => Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) volume := by
      have heq : (fun y : Torus m => Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) =ᵐ[volume]
          fun y : Torus m => max (Real.log ‖torusEval A y‖) (Real.log ‖torusEval B y‖) := by
        filter_upwards [hA_ae, hB_ae] with y hyA hyB
        have hposA : 0 < ‖torusEval A y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyA)
        have hposB : 0 < ‖torusEval B y‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hyB)
        rcases le_total ‖torusEval A y‖ ‖torusEval B y‖ with h | h
        · rw [max_eq_right h, max_eq_right (Real.log_le_log hposA h)]
        · rw [max_eq_left h, max_eq_left (Real.log_le_log hposB h)]
      exact (hA_int.sup hB_int).congr heq.symm
    have hH_le_F : (∫ y : Torus m, Real.log (max ‖torusEval A y‖ ‖torusEval B y‖)) ≤ logMeasure F := by
      rw [hF_fub]
      refine integral_mono_ae hmax_int hℓ_int ?_
      filter_upwards [hA_ae, hB_ae, hlogA_le, hlogB_le] with y hyA hyB hleA hleB
      rcases le_total ‖torusEval A y‖ ‖torusEval B y‖ with h | h
      · rw [max_eq_right h]; exact hleB
      · rw [max_eq_left h]; exact hleA
    exact exclude_alt2_unequal_mod hA0 hB0 hAB_ne hn hvert hmax_int (hH_le_F.trans hlog) hmod
  · push Not at hmod
    exact exclude_alt2_equal_mod hF0 hF_nn hG_nn hnorm_eq hcop hdim hlog hA0 hB0 hAB_ne hn hvert hmod

/-! ### Part 4: Main Output of Section 2 (`good_matched_direction`) -/

/-- Main output of Draft 27, Section 2:
For any nonzero `P : Laurent (Index s)` coprime to `invert P` with `2 ≤ newtonDim P` and
`logMeasure P ≤ Real.log rho`, there exist `m ≥ 1`, polynomials `F, G : Laurent (Index (m + 1))`
with nonnegative `t`-degrees, and `j ≥ 1` such that:
- `logMeasure F = logMeasure P`,
- `∀ x, ‖torusEval F x‖ = ‖torusEval G x‖`,
- `IsRelPrime F G`,
- `layer F 0 ≠ 0`, `layer F 0 = layer G 0`,
- `∀ i < j, layer F i = layer G i`,
- `layer F j ≠ layer G j`,
- `layer F j - layer G j` is NOT of the form `single v c * layer F 0`. -/
theorem good_matched_direction {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P))
    (hdim : 2 ≤ newtonDim P) (hlog : logMeasure P ≤ Real.log rho) :
    ∃ (m : ℕ) (F G : Laurent (Index (m + 1))) (j : ℕ),
      1 ≤ m ∧ 1 ≤ j ∧
      F ≠ 0 ∧ G ≠ 0 ∧
      (∀ v ∈ F.coeff.support, 0 ≤ headIdx v) ∧
      (∀ v ∈ G.coeff.support, 0 ≤ headIdx v) ∧
      logMeasure F = logMeasure P ∧
      (∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖) ∧
      IsRelPrime F G ∧
      layer F 0 ≠ 0 ∧
      (∀ i < j, layer F i = layer G i) ∧
      layer F j ≠ layer G j ∧
      ¬ ∃ (c : ℤ) (v : Index m),
        layer F j - layer G j = AddMonoidAlgebra.single v c * layer F 0 := by
  classical
  -- Step 1: Reduce to full rank `r = newtonDim P = m + 1` with `m ≥ 1`.
  obtain ⟨Q, hQ_ne, hQ_cop, hQ_dim, hQ_log⟩ := reduce_to_full_rank hP hcop
  generalize hr_eq : newtonDim P = r at Q hQ_ne hQ_cop hQ_dim hQ_log hdim
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  have hr2 : 2 ≤ m + 1 := hdim
  have hm1 : 1 ≤ m := by omega
  have hQ_log_rho : logMeasure Q ≤ Real.log rho := hQ_log.le.trans hlog
  have hlog_rho_lt2 : Real.log rho < Real.log 2 :=
    log_rho_lt_log_three_halves.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hQ_log_lt2 : logMeasure Q < Real.log 2 := hQ_log_rho.trans_lt hlog_rho_lt2
  -- Step 2: Apply Lemma `le:geo` to `Q : Laurent (Index (m + 1))`.
  have hgeo := lemma_geo hr2 hQ_ne hQ_cop (by omega) hQ_log_lt2
  -- Helper: given a primitive weight `w`, apply `extend_primitive_weight` and shift `Q` and `single v ε * invert Q`
  -- by `-(minWeight w Q)` in coordinate `0`.
  have hbuild_FG : ∀ (w : Fin (m + 1) → ℤ) (ε : ℤ) (v : Index (m + 1)),
      IsPrimitiveWeight w → (ε = 1 ∨ ε = -1) →
      minWeight (fun i => (w i : ℝ)) Q =
        minWeight (fun i => (w i : ℝ)) (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q) →
      ∃ (e : Index (m + 1) ≃+ Index (m + 1)) (mw : ℤ) (F G : Laurent (Index (m + 1))),
        (∀ u : Index (m + 1), headIdx (e u) = ∑ i : Fin (m + 1), w i * ofLex u i) ∧
        (mw : ℝ) = minWeight (fun i => (w i : ℝ)) Q ∧
        F = Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e Q) ∧
        G = Manuscript.D26.shiftPoly (consIdx (-mw) 0)
          (mapLaurent e (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q)) ∧
        F ≠ 0 ∧ G ≠ 0 ∧
        (∀ u ∈ F.coeff.support, 0 ≤ headIdx u) ∧
        (∀ u ∈ G.coeff.support, 0 ≤ headIdx u) ∧
        logMeasure F = logMeasure P ∧
        newtonDim F = m + 1 ∧
        (∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖) ∧
        IsRelPrime F G ∧
        layer F 0 ≠ 0 ∧ layer G 0 ≠ 0 := by
    intro w ε v hprim hε hmin_eq
    obtain ⟨e, he_head⟩ := extend_primitive_weight hprim
    let L := AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q
    have hL_ne : L ≠ 0 := by
      have hu := single_pm_isUnit hε v
      intro h0
      have hinv0 : FirstLimit.Sparse.invert Q = 0 := hu.mul_right_eq_zero.mp h0
      have := congrArg FirstLimit.Sparse.invert hinv0
      rw [invert_involutive, map_zero] at this; exact hQ_ne this
    obtain ⟨u₀, hu₀_supp, hu₀_min⟩ := exists_mem_minWeight (fun i => (w i : ℝ)) hQ_ne
    let mw : ℤ := ∑ i : Fin (m + 1), w i * ofLex u₀ i
    have hmw_eq : (mw : ℝ) = minWeight (fun i => (w i : ℝ)) Q := by
      rw [← hu₀_min]; unfold dotW mw; push_cast; rfl
    let F := Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e Q)
    let G := Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e L)
    have hQ_e_ne : mapLaurent e Q ≠ 0 := fun h0 => by
      have := congrArg (mapLaurent e.symm) h0
      rw [mapLaurent_symm_cancel, map_zero] at this; exact hQ_ne this
    have hL_e_ne : mapLaurent e L ≠ 0 := fun h0 => by
      have := congrArg (mapLaurent e.symm) h0
      rw [mapLaurent_symm_cancel, map_zero] at this; exact hL_ne this
    have hF_ne : F ≠ 0 := shiftPoly_ne_zero hQ_e_ne _
    have hG_ne : G ≠ 0 := shiftPoly_ne_zero hL_e_ne _
    have hdot_head : ∀ x : Index (m + 1), dotW (fun i => (w i : ℝ)) x = (headIdx (e x) : ℝ) := fun x => by
      change dotW (fun i => (w i : ℝ)) x = ((ofLex (e x) 0 : ℤ) : ℝ)
      rw [he_head x]; unfold dotW; push_cast; rfl
    have hF_nn : ∀ u ∈ F.coeff.support, 0 ≤ headIdx u := fun u hu => by
      rw [shiftPoly_support, mem_image] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      have hy' : e.symm y ∈ Q.coeff.support := by
        rw [Finsupp.mem_support_iff] at hy ⊢
        rwa [← mapLaurent_coeff e Q (e.symm y), AddEquiv.apply_symm_apply]
      have hle := minWeight_le (fun i => (w i : ℝ)) hy'
      rw [← hmw_eq, hdot_head, AddEquiv.apply_symm_apply] at hle
      have hleZ : mw ≤ headIdx y := by exact_mod_cast hle
      rw [headIdx_add, headIdx_consIdx]; omega
    have hG_nn : ∀ u ∈ G.coeff.support, 0 ≤ headIdx u := fun u hu => by
      rw [shiftPoly_support, mem_image] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      have hy' : e.symm y ∈ L.coeff.support := by
        rw [Finsupp.mem_support_iff] at hy ⊢
        rwa [← mapLaurent_coeff e L (e.symm y), AddEquiv.apply_symm_apply]
      have hle := minWeight_le (fun i => (w i : ℝ)) hy'
      rw [← hmin_eq, ← hmw_eq, hdot_head, AddEquiv.apply_symm_apply] at hle
      have hleZ : mw ≤ headIdx y := by exact_mod_cast hle
      rw [headIdx_add, headIdx_consIdx]; omega
    have hF_log : logMeasure F = logMeasure P := by
      dsimp only [F]; rw [shiftPoly_logMeasure, mapLaurent_logMeasure, hQ_log]
    have hF_dim : newtonDim F = m + 1 := by
      dsimp only [F]; unfold newtonDim
      rw [shiftPoly_diffSpace, mapLaurent_diffSpace, LinearEquiv.finrank_map_eq]
      exact hQ_dim
    have hnorm : ∀ x : Torus (m + 1), ‖torusEval F x‖ = ‖torusEval G x‖ := fun x => by
      dsimp only [F, G, L]
      rw [shiftPoly_norm_eval, shiftPoly_norm_eval, mapLaurent_eval, mapLaurent_eval,
        torusEval_single_pm_norm hε, torusEval_invert_norm]
    have hFG_cop : IsRelPrime F G := by
      have hQL_cop : IsRelPrime Q L := by
        intro d hdQ hdL
        have hdinv : d ∣ FirstLimit.Sparse.invert Q := by
          have := mul_dvd_mul_left (AddMonoidAlgebra.single (-v) ε) hdL
          have hu : AddMonoidAlgebra.single (-v) ε * L = FirstLimit.Sparse.invert Q := by
            dsimp only [L]
            rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
              show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num]
            exact one_mul _
          rw [hu] at this
          exact dvd_trans (dvd_mul_left d _) this
        exact hQ_cop hdQ hdinv
      exact shiftPoly_coprime (mapLaurent_coprime e hQL_cop) _ _
    have hF0_ne : layer F 0 ≠ 0 := by
      intro h0
      have hc := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx (e u₀))) h0
      rw [layer_coeff, Nat.cast_zero,
        show F = Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e Q) from rfl,
        shiftPoly_coeff] at hc
      have hsub_eq : consIdx 0 (tailIdx (e u₀)) - consIdx (-mw) 0 = e u₀ := by
        have hhd : headIdx (e u₀) = mw := he_head u₀
        apply ofLex.injective; ext i
        cases i using Fin.cases with
        | zero =>
          change (0 : ℤ) - (-mw) = ofLex (e u₀) 0
          rw [show ofLex (e u₀) 0 = headIdx (e u₀) from rfl, hhd]; ring
        | succ j =>
          change ofLex (tailIdx (e u₀)) j - 0 = ofLex (e u₀) j.succ
          simp [tailIdx, Fin.tail]
      rw [hsub_eq, mapLaurent_coeff] at hc
      exact Finsupp.mem_support_iff.mp hu₀_supp hc
    have hG0_ne : layer G 0 ≠ 0 := by
      obtain ⟨u₁, hu₁_supp, hu₁_min⟩ := exists_mem_minWeight (fun i => (w i : ℝ)) hL_ne
      intro h0
      have hc := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx (e u₁))) h0
      rw [layer_coeff, Nat.cast_zero,
        show G = Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e L) from rfl,
        shiftPoly_coeff] at hc
      have hhd : headIdx (e u₁) = mw := by
        have h1 : (headIdx (e u₁) : ℝ) = (mw : ℝ) := by
          rw [← hdot_head u₁, hu₁_min, ← hmin_eq, hmw_eq]
        exact_mod_cast h1
      have hsub_eq : consIdx 0 (tailIdx (e u₁)) - consIdx (-mw) 0 = e u₁ := by
        apply ofLex.injective; ext i
        cases i using Fin.cases with
        | zero =>
          change (0 : ℤ) - (-mw) = ofLex (e u₁) 0
          rw [show ofLex (e u₁) 0 = headIdx (e u₁) from rfl, hhd]; ring
        | succ j =>
          change ofLex (tailIdx (e u₁)) j - 0 = ofLex (e u₁) j.succ
          simp [tailIdx, Fin.tail]
      rw [hsub_eq, mapLaurent_coeff] at hc
      exact Finsupp.mem_support_iff.mp hu₁_supp hc
    exact ⟨e, mw, F, G, he_head, hmw_eq, rfl, rfl, hF_ne, hG_ne, hF_nn, hG_nn,
      hF_log, hF_dim, hnorm, hFG_cop, hF0_ne, hG0_ne⟩
  rcases hgeo with hAlt1 | hAlt2
  · -- Alternative 1 holds: extract `(m, F, G, j)`.
    obtain ⟨w, ε, v, hprim, hm, hnot_mon⟩ := hAlt1
    have hmin_eq := minWeight_eq_of_isMatchedAt hQ_ne hm
    obtain ⟨e, mw, F, G, he_head, hmw_eq, hF_def, hG_def, hF_ne, hG_ne, hF_nn, hG_nn,
      hF_log, _, hnorm, hFG_cop, hF0_ne, _⟩ := hbuild_FG w ε v hprim hm.1 hmin_eq
    let L := AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q
    have hdot_head : ∀ x : Index (m + 1), dotW (fun i => (w i : ℝ)) x = (headIdx (e x) : ℝ) := fun x => by
      rw [he_head x]; unfold dotW; push_cast; rfl
    -- Show `F - G ≠ 0`, `layer F 0 = layer G 0`, and first nonzero layer `j` corresponds to `facePoly w (Q - L)`.
    have hFG_ne : F - G ≠ 0 := by
      intro h0
      have hFG_eq : F = G := sub_eq_zero.mp h0
      rw [hF_def, hG_def] at hFG_eq
      have hQL : Q = L := by
        have h1 : mapLaurent e Q = mapLaurent e L := by
          have := congrArg (Manuscript.D26.shiftPoly (-(consIdx (-mw) 0))) hFG_eq
          unfold Manuscript.D26.shiftPoly at this
          rw [← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
            mul_one, show (AddMonoidAlgebra.single (0 : Index (m + 1)) (1 : ℤ) : Laurent (Index (m + 1))) = 1 from rfl,
            one_mul, one_mul] at this
          exact this
        have := congrArg (mapLaurent e.symm) h1
        rwa [mapLaurent_symm_cancel, mapLaurent_symm_cancel] at this
      apply hnot_mon
      refine ⟨0, 0, ?_⟩
      have hQL0 : Q - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q = 0 := sub_eq_zero.mpr hQL
      rw [hQL0, AddMonoidAlgebra.single_zero, zero_mul]
      ext x; simp [facePoly_coeff]
    have hFG_nn : ∀ u ∈ (F - G).coeff.support, 0 ≤ headIdx u := fun u hu => by
      rw [Finsupp.mem_support_iff] at hu
      by_cases h1 : u ∈ F.coeff.support
      · exact hF_nn u h1
      · have h2 : u ∈ G.coeff.support := by
          rw [Finsupp.mem_support_iff]
          intro hG0; exact hu (by change F.coeff u - G.coeff u = 0; rw [Finsupp.notMem_support_iff.mp h1, hG0]; ring)
        exact hG_nn u h2
    have hlayer0_eq : layer F 0 = layer G 0 := by
      ext u
      rw [layer_coeff, layer_coeff, Nat.cast_zero, hF_def, hG_def, shiftPoly_coeff, shiftPoly_coeff]
      set x := e.symm (consIdx 0 u - consIdx (-mw) 0)
      have hx_e : e x = consIdx 0 u - consIdx (-mw) 0 := AddEquiv.apply_symm_apply e _
      rw [← hx_e, mapLaurent_coeff, mapLaurent_coeff]
      have hdot_x : dotW (fun i => (w i : ℝ)) x = minWeight (fun i => (w i : ℝ)) Q := by
        rw [hdot_head x, hx_e, ← hmw_eq]
        have hhd : headIdx (consIdx 0 u - consIdx (-mw) 0) = mw := by
          change (0 : ℤ) - (-mw) = mw; ring
        rw [hhd]
      have hc := congrArg (fun R : Laurent (Index (m + 1)) => R.coeff x) hm.2
      rw [facePoly_coeff, facePoly_coeff, ← hmin_eq,
        ite_eq_left_iff.mpr fun h => absurd hdot_x h,
        ite_eq_left_iff.mpr fun h => absurd hdot_x h] at hc
      exact hc
    have hex_j : ∃ k : ℕ, layer (F - G) k ≠ 0 := by
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr (fun h => hFG_ne (AddMonoidAlgebra.ext h))
      refine ⟨(headIdx u).toNat, fun h0 => ?_⟩
      have hc := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx u)) h0
      rw [layer_coeff, Int.toNat_of_nonneg (hFG_nn u hu), consIdx_head_tail] at hc
      exact Finsupp.mem_support_iff.mp hu hc
    let j : ℕ := Nat.find hex_j
    have hj_ne : layer (F - G) j ≠ 0 := Nat.find_spec hex_j
    have hj_min : ∀ k < j, layer (F - G) k = 0 := fun k hk => of_not_not (Nat.find_min hex_j hk)
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hj_eq : j = 0 := by omega
      apply hj_ne; rw [hj_eq, layer_sub, hlayer0_eq, sub_self]
    have hlt_eq : ∀ i < j, layer F i = layer G i := fun i hi => by
      have := hj_min i hi; rw [layer_sub] at this; exact sub_eq_zero.mp this
    have hj_diff_ne : layer F j ≠ layer G j := fun heq => hj_ne (by rw [layer_sub, heq, sub_self])
    -- Check `layer F j - layer G j ≠ single v' c * layer F 0`.
    have hnot_mon_layer : ¬ ∃ (c : ℤ) (v' : Index m),
        layer F j - layer G j = AddMonoidAlgebra.single v' c * layer F 0 := by
      rintro ⟨c, v', hcv⟩
      apply hnot_mon
      refine ⟨c, e.symm (consIdx (j : ℤ) v'), ?_⟩
      have hFG_coeff : ∀ x : Index (m + 1),
          (F - G).coeff (e x + consIdx (-mw) 0) = (Q - L).coeff x := fun x => by
        change F.coeff (e x + consIdx (-mw) 0) - G.coeff (e x + consIdx (-mw) 0) = Q.coeff x - L.coeff x
        rw [hF_def, hG_def, shiftPoly_coeff, shiftPoly_coeff, add_sub_cancel_right,
          mapLaurent_coeff, mapLaurent_coeff]
      have hQL_ne : Q - L ≠ 0 := by
        intro h0; apply hFG_ne
        ext u
        have h := hFG_coeff (e.symm (u - consIdx (-mw) 0))
        rw [AddEquiv.apply_symm_apply, sub_add_cancel, h0] at h
        exact h
      have hQL_min : minWeight (fun i => (w i : ℝ)) (Q - L) = ((mw + (j : ℤ) : ℤ) : ℝ) := by
        apply le_antisymm
        · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr (fun h => hj_ne (AddMonoidAlgebra.ext h))
          let x := e.symm (consIdx (j : ℤ) u - consIdx (-mw) 0)
          have hx_e : e x = consIdx (j : ℤ) u - consIdx (-mw) 0 := AddEquiv.apply_symm_apply e _
          have hx_supp : x ∈ (Q - L).coeff.support := by
            rw [Finsupp.mem_support_iff, ← hFG_coeff x, hx_e, sub_add_cancel]
            rw [Finsupp.mem_support_iff, layer_coeff] at hu; exact hu
          have hdot : dotW (fun i => (w i : ℝ)) x = ((mw + (j : ℤ) : ℤ) : ℝ) := by
            rw [hdot_head x, hx_e]
            have hhd : headIdx (consIdx (j : ℤ) u - consIdx (-mw) 0) = mw + (j : ℤ) := by
              change (j : ℤ) - (-mw) = mw + (j : ℤ); ring
            rw [hhd]
          rw [← hdot]; exact minWeight_le _ hx_supp
        · obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight (fun i => (w i : ℝ)) hQL_ne
          rw [← hxm, hdot_head x]
          have hu_supp : e x + consIdx (-mw) 0 ∈ (F - G).coeff.support := by
            rw [Finsupp.mem_support_iff, hFG_coeff x]; exact Finsupp.mem_support_iff.mp hx
          have hnn := hFG_nn _ hu_supp
          have hhd_eq : headIdx (e x + consIdx (-mw) 0) = headIdx (e x) - mw := by
            rw [headIdx_add, headIdx_consIdx]; ring
          have hk_ge : j ≤ (headIdx (e x + consIdx (-mw) 0)).toNat := by
            by_contra hlt
            push Not at hlt
            have h0 := hj_min _ hlt
            have hc := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx (e x + consIdx (-mw) 0))) h0
            rw [layer_coeff, Int.toNat_of_nonneg hnn, consIdx_head_tail] at hc
            exact Finsupp.mem_support_iff.mp hu_supp hc
          have hZ : mw + (j : ℤ) ≤ headIdx (e x) := by omega
          exact_mod_cast hZ
      ext x
      rw [facePoly_coeff, single_mul_coeff, facePoly_coeff, hQL_min, ← hmw_eq, hdot_head x]
      have hdot_sub : dotW (fun i => (w i : ℝ)) (x - e.symm (consIdx (j : ℤ) v')) =
          (headIdx (e x) - (j : ℤ) : ℝ) := by
        rw [dotW_sub, hdot_head x, hdot_head, AddEquiv.apply_symm_apply, headIdx_consIdx]
      rw [hdot_sub]
      by_cases hhd : headIdx (e x) = mw + (j : ℤ)
      · have h1 : (headIdx (e x) : ℝ) = ((mw + (j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhd
        have h2 : (headIdx (e x) : ℝ) - (j : ℤ) = (mw : ℝ) := by
          have : (headIdx (e x) : ℝ) = (mw : ℝ) + (j : ℤ) := by exact_mod_cast hhd
          linarith
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
        have hlayer_j := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx (e x))) hcv
        rw [← layer_sub, layer_coeff, single_mul_coeff, layer_coeff, Nat.cast_zero] at hlayer_j
        have hlhs : consIdx (j : ℤ) (tailIdx (e x)) = e x + consIdx (-mw) 0 := by
          apply ofLex.injective; ext i
          cases i using Fin.cases with
          | zero => change (j : ℤ) = ofLex (e x) 0 + (-mw); rw [show ofLex (e x) 0 = headIdx (e x) from rfl, hhd]; ring
          | succ k => change ofLex (tailIdx (e x)) k = ofLex (e x) k.succ + 0; simp [tailIdx, Fin.tail]
        have hrhs : consIdx 0 (tailIdx (e x) - v') - consIdx (-mw) 0 =
            e (x - e.symm (consIdx (j : ℤ) v')) := by
          rw [map_sub, AddEquiv.apply_symm_apply]
          apply ofLex.injective; ext i
          cases i using Fin.cases with
          | zero =>
            change (0 : ℤ) - (-mw) = ofLex (e x) 0 - (j : ℤ)
            rw [show ofLex (e x) 0 = headIdx (e x) from rfl, hhd]; ring
          | succ k =>
            change ofLex (tailIdx (e x)) k - ofLex v' k - 0 = ofLex (e x) k.succ - ofLex v' k
            simp [tailIdx, Fin.tail]
        rw [hlhs, hFG_coeff x, hF_def, shiftPoly_coeff, hrhs, mapLaurent_coeff] at hlayer_j
        exact hlayer_j
      · have h1 : (headIdx (e x) : ℝ) ≠ ((mw + (j : ℤ) : ℤ) : ℝ) := fun h => hhd (by exact_mod_cast h)
        have h2 : (headIdx (e x) : ℝ) - (j : ℤ) ≠ (mw : ℝ) := fun h => by
          apply hhd
          have hR : (headIdx (e x) : ℝ) = ((mw + (j : ℤ) : ℤ) : ℝ) := by push_cast at h ⊢; linarith
          exact_mod_cast hR
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
    exact ⟨m, F, G, j, hm1, hj_pos, hF_ne, hG_ne, hF_nn, hG_nn, hF_log, hnorm, hFG_cop,
      hF0_ne, hlt_eq, hj_diff_ne, hnot_mon_layer⟩
  · -- Alternative 2 is excluded by `exclude_alt2`!
    exfalso
    obtain ⟨w, ε, v, n₀, hprim, hε, hn₀_ne, hw_orth, hmin_eq, hface_ne, hface_pert⟩ := hAlt2
    obtain ⟨e, mw, F, G, he_head, hmw_eq, hF_def, hG_def, hF_ne, hG_ne, hF_nn, hG_nn,
      hF_log, hF_dim, hnorm, hFG_cop, hF0_ne, hG0_ne⟩ := hbuild_FG w ε v hprim hε hmin_eq
    let L := AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q
    have hdot_head : ∀ x : Index (m + 1), dotW (fun i => (w i : ℝ)) x = (headIdx (e x) : ℝ) := fun x => by
      rw [he_head x]; unfold dotW; push_cast; rfl
    have hn₀_head : headIdx (e n₀) = 0 := by
      have : (headIdx (e n₀) : ℝ) = 0 := by rw [← hdot_head n₀]; exact hw_orth
      exact_mod_cast this
    let n_tail : Index m := tailIdx (e n₀)
    have hn_tail_ne : n_tail ≠ 0 := by
      intro h0
      have h0' : tailIdx (e n₀) = 0 := h0
      apply hn₀_ne
      apply e.injective
      rw [map_zero, ← consIdx_head_tail (e n₀), hn₀_head, h0']
      apply ofLex.injective; ext i; cases i using Fin.cases <;> rfl
    -- `layer F 0 ≠ layer G 0` because `facePoly w Q ≠ facePoly w L`.
    have hAB_ne : layer F 0 ≠ layer G 0 := by
      intro heq
      apply hface_ne
      ext x
      rw [facePoly_coeff, facePoly_coeff, ← hmin_eq, ← hmw_eq, hdot_head x]
      by_cases hhd : headIdx (e x) = mw
      · have hhdR : (headIdx (e x) : ℝ) = (mw : ℝ) := by exact_mod_cast hhd
        rw [ite_eq_left_iff.mpr fun h => absurd hhdR h, ite_eq_left_iff.mpr fun h => absurd hhdR h]
        have hc := congrArg (fun R : Laurent (Index m) => R.coeff (tailIdx (e x))) heq
        rw [layer_coeff, layer_coeff, Nat.cast_zero, hF_def, hG_def, shiftPoly_coeff, shiftPoly_coeff] at hc
        have hsub_eq : consIdx 0 (tailIdx (e x)) - consIdx (-mw) 0 = e x := by
          apply ofLex.injective; ext i
          cases i using Fin.cases with
          | zero => change (0 : ℤ) - (-mw) = ofLex (e x) 0; rw [show ofLex (e x) 0 = headIdx (e x) from rfl, hhd]; ring
          | succ k => change ofLex (tailIdx (e x)) k - 0 = ofLex (e x) k.succ; simp [tailIdx, Fin.tail]
        rwa [hsub_eq, mapLaurent_coeff, mapLaurent_coeff] at hc
      · have hhdR : (headIdx (e x) : ℝ) ≠ (mw : ℝ) := fun h => hhd (by exact_mod_cast h)
        rw [ite_eq_right_iff.mpr fun h => absurd h hhdR, ite_eq_right_iff.mpr fun h => absurd h hhdR]
    -- Transport `hface_pert` to `layer F 0` and `layer G 0`.
    have hvert : ∀ u : Fin m → ℝ, dotW u n_tail ≠ 0 → facePoly u (layer F 0) = facePoly u (layer G 0) := by
      intro u hu
      let u_ext : Fin (m + 1) → ℝ := Fin.cons 0 u
      let u_pull : Fin (m + 1) → ℝ := fun i => dotW u_ext (e (toLex (Pi.single i 1)))
      have hdot_pull : ∀ x : Index (m + 1), dotW u_pull x = dotW u_ext (e x) := fun x => by
        have hlin : ∀ (S : Finset (Fin (m + 1))) (f : Fin (m + 1) → Index (m + 1)),
            dotW u_ext (∑ i ∈ S, f i) = ∑ i ∈ S, dotW u_ext (f i) := by
          intro S f
          induction S using Finset.cons_induction with
          | empty => simp [dotW_zero]
          | cons a t ha ih => rw [sum_cons, sum_cons, dotW_add, ih]
        have hzsmul : ∀ (a : ℤ) (y : Index (m + 1)), dotW u_ext (a • y) = (a : ℝ) * dotW u_ext y := by
          intro a y
          simp only [dotW, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change u_ext i * ((a * ofLex y i : ℤ) : ℝ) = _
          push_cast; ring
        conv_rhs => rw [index_basis_sum x, map_sum, hlin]
        change ∑ i : Fin (m + 1), u_pull i * (ofLex x i : ℝ) =
          ∑ i : Fin (m + 1), dotW u_ext (e (ofLex x i • toLex (Pi.single i 1)))
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, hzsmul, mul_comm]
      have hdot_ext : ∀ y : Index (m + 1), dotW u_ext y = dotW u (tailIdx y) := fun y => by
        unfold dotW u_ext
        rw [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ => by simp [Fin.cons_succ, tailIdx, Fin.tail]
      have hu_pull_n₀ : dotW u_pull n₀ ≠ 0 := by
        rw [hdot_pull, hdot_ext]; exact hu
      have hfeq := hface_pert u_pull hu_pull_n₀
      -- Compare `layer F 0` and `facePoly w Q` via `e`.
      have hlayer_coeff_eq : ∀ (R : Laurent (Index (m + 1))) (u' : Index m),
          (layer (Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e R)) 0).coeff u' =
            R.coeff (e.symm (consIdx mw u')) := fun R u' => by
        rw [layer_coeff, Nat.cast_zero, shiftPoly_coeff]
        have hsub : consIdx 0 u' - consIdx (-mw) 0 = consIdx mw u' := by
          apply ofLex.injective; ext i
          cases i using Fin.cases with
          | zero => change (0 : ℤ) - (-mw) = mw; ring
          | succ k => change ofLex u' k - 0 = ofLex u' k; ring
        rw [hsub]
        conv_lhs => rw [← e.apply_symm_apply (consIdx mw u')]
        exact mapLaurent_coeff e R _
      have hmin_transfer : ∀ (R : Laurent (Index (m + 1))), R ≠ 0 →
          minWeight (fun i => (w i : ℝ)) R = (mw : ℝ) →
          minWeight u (layer (Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e R)) 0) =
            minWeight u_pull (facePoly (fun i => (w i : ℝ)) R) := by
        intro R hR hminR
        set A_R := layer (Manuscript.D26.shiftPoly (consIdx (-mw) 0) (mapLaurent e R)) 0
        have hFR_ne : facePoly (fun i => (w i : ℝ)) R ≠ 0 := facePoly_ne_zero _ hR
        have hAR_ne : A_R ≠ 0 := by
          obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr (fun h => hFR_ne (AddMonoidAlgebra.ext h))
          rw [facePoly_support, mem_filter] at hx
          have hhd : headIdx (e x) = mw := by
            have : (headIdx (e x) : ℝ) = (mw : ℝ) := by rw [← hdot_head x, hx.2, hminR]
            exact_mod_cast this
          intro h0
          have hc := congrArg (fun S : Laurent (Index m) => S.coeff (tailIdx (e x))) h0
          rw [hlayer_coeff_eq, show consIdx mw (tailIdx (e x)) = e x by rw [← hhd, consIdx_head_tail],
            AddEquiv.symm_apply_apply] at hc
          exact Finsupp.mem_support_iff.mp hx.1 hc
        apply le_antisymm
        · obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight u_pull hFR_ne
          rw [facePoly_support, mem_filter] at hx
          have hhd : headIdx (e x) = mw := by
            have : (headIdx (e x) : ℝ) = (mw : ℝ) := by rw [← hdot_head x, hx.2, hminR]
            exact_mod_cast this
          have hmem : tailIdx (e x) ∈ A_R.coeff.support := by
            rw [Finsupp.mem_support_iff, hlayer_coeff_eq,
              show consIdx mw (tailIdx (e x)) = e x by rw [← hhd, consIdx_head_tail],
              AddEquiv.symm_apply_apply]
            exact Finsupp.mem_support_iff.mp hx.1
          rw [← hxm, hdot_pull x, hdot_ext (e x)]
          exact minWeight_le u hmem
        · obtain ⟨v', hv', hv'm⟩ := exists_mem_minWeight u hAR_ne
          let x := e.symm (consIdx mw v')
          have hx_mem : x ∈ (facePoly (fun i => (w i : ℝ)) R).coeff.support := by
            rw [facePoly_support, mem_filter, Finsupp.mem_support_iff]
            rw [Finsupp.mem_support_iff, hlayer_coeff_eq] at hv'
            refine ⟨hv', ?_⟩
            rw [hdot_head x, AddEquiv.apply_symm_apply, headIdx_consIdx, hminR]
          rw [← hv'm]
          have hdot_eq : dotW u v' = dotW u_pull x := by
            rw [hdot_pull x, hdot_ext (e x), AddEquiv.apply_symm_apply, tailIdx_consIdx]
          rw [hdot_eq]
          exact minWeight_le u_pull hx_mem
      have hmin_F := hmin_transfer Q hQ_ne hmw_eq.symm
      have hL_ne : L ≠ 0 := by
        intro h0
        have hL0 : AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert Q = 0 := h0
        apply hG_ne; rw [hG_def, hL0, map_zero, Manuscript.D26.shiftPoly, mul_zero]
      have hmin_G := hmin_transfer L hL_ne (hmin_eq.symm.trans hmw_eq.symm)
      ext v'
      rw [facePoly_coeff, facePoly_coeff, hF_def, hG_def, hmin_F, hmin_G, hlayer_coeff_eq,
        hlayer_coeff_eq]
      let x := e.symm (consIdx mw v')
      have hdot_eq : dotW u v' = dotW u_pull x := by
        rw [hdot_pull x, hdot_ext (e x), AddEquiv.apply_symm_apply, tailIdx_consIdx]
      have hdot_w : dotW (fun i => (w i : ℝ)) x = (mw : ℝ) := by
        rw [hdot_head x, AddEquiv.apply_symm_apply, headIdx_consIdx]
      have hcx := congrArg (fun R : Laurent (Index (m + 1)) => R.coeff x) hfeq
      rw [facePoly_coeff, facePoly_coeff, facePoly_coeff, facePoly_coeff,
        ← hmin_eq, ← hmw_eq, ite_eq_left_iff.mpr fun h => absurd hdot_w h,
        ite_eq_left_iff.mpr fun h => absurd hdot_w h] at hcx
      rw [hdot_eq]
      exact hcx
    exact exclude_alt2 hF_ne hF_nn hG_nn hnorm hFG_cop hF_dim (hF_log.trans_le hlog)
      hF0_ne hG0_ne hAB_ne hn_tail_ne hvert

end FirstLimit
