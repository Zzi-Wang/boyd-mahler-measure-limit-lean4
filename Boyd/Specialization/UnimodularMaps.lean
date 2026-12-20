module

public import Boyd.Specialization.EnergyBounds
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D26
open Manuscript.D23
variable {s : ℕ}

def toRat (v : Index s) : Fin s → ℚ := fun i => (ofLex v i : ℚ)

def toRatHom : Index s →+ (Fin s → ℚ) where
  toFun := toRat
  map_zero' := by ext i; change ((0 : ℤ) : ℚ) = 0; simp
  map_add' x y := by ext i; change ((ofLex x i + ofLex y i : ℤ) : ℚ) = _; push_cast; rfl

def diffSpace (P : Laurent (Index s)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ { w | ∃ u ∈ P.coeff.support, ∃ v ∈ P.coeff.support, w = toRat u - toRat v }

def newtonDim (P : Laurent (Index s)) : ℕ := Module.finrank ℚ (diffSpace P)
def jointDim (A B : Laurent (Index s)) : ℕ := Module.finrank ℚ (diffSpace A ⊔ diffSpace B : Submodule ℚ (Fin s → ℚ))

def shiftPoly (m : Index s) (P : Laurent (Index s)) : Laurent (Index s) :=
  AddMonoidAlgebra.single m (1 : ℤ) * P

theorem shiftPoly_coeff (m : Index s) (P : Laurent (Index s)) (v : Index s) :
    (shiftPoly m P).coeff v = P.coeff (v - m) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [shiftPoly]
  | add p q hp hq =>
    simp only [shiftPoly, mul_add] at hp hq ⊢
    change (AddMonoidAlgebra.single m (1 : ℤ) * p).coeff v +
      (AddMonoidAlgebra.single m (1 : ℤ) * q).coeff v = p.coeff (v - m) + q.coeff (v - m)
    rw [hp, hq]
  | single u a =>
    simp only [shiftPoly, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.coeff_single]
    by_cases h : m + u = v
    · have h' : u = v - m := by rw [← h, add_sub_cancel_left]
      simp [h']
    · have h' : u ≠ v - m := fun hu => h (by rw [hu, add_sub_cancel])
      rw [Finsupp.single_apply, Finsupp.single_apply,
        ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h')]

theorem shiftPoly_support (m : Index s) (P : Laurent (Index s)) :
    (shiftPoly m P).coeff.support = P.coeff.support.image (fun v => m + v) := by
  ext v
  simp only [Finsupp.mem_support_iff, shiftPoly_coeff, mem_image]
  constructor
  · intro hv
    exact ⟨v - m, hv, by abel⟩
  · rintro ⟨u, hu, rfl⟩
    simpa [add_sub_cancel_left] using hu

theorem shiftPoly_ne_zero {P : Laurent (Index s)} (hp : P ≠ 0) (m : Index s) :
    shiftPoly m P ≠ 0 := by
  intro hz
  have h1 : (AddMonoidAlgebra.single (-m) (1 : ℤ)) * shiftPoly m P = P := by
    unfold shiftPoly
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
    exact one_mul P
  rw [hz, mul_zero] at h1
  exact hp h1.symm

theorem shiftPoly_diffSpace (m : Index s) (P : Laurent (Index s)) :
    diffSpace (shiftPoly m P) = diffSpace P := by
  unfold diffSpace
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, shiftPoly_support, mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u, hu, v, hv, ?_⟩
    ext i
    change ((ofLex m i + ofLex u i : ℤ) : ℚ) - ((ofLex m i + ofLex v i : ℤ) : ℚ) =
      (ofLex u i : ℚ) - (ofLex v i : ℚ)
    push_cast; ring
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨m + u, ⟨u, hu, rfl⟩, m + v, ⟨v, hv, rfl⟩, ?_⟩
    ext i
    change (ofLex u i : ℚ) - (ofLex v i : ℚ) =
      ((ofLex m i + ofLex u i : ℤ) : ℚ) - ((ofLex m i + ofLex v i : ℤ) : ℚ)
    push_cast; ring

theorem shiftPoly_norm_eval (m : Index s) (P : Laurent (Index s)) (x : Torus s) :
    ‖torusEval (shiftPoly m P) x‖ = ‖torusEval P x‖ := by
  rw [shiftPoly, eval_mul, norm_mul]
  have h1 : torusEval (AddMonoidAlgebra.single m (1 : ℤ)) x = charF m x := by
    rw [← evalHom_apply, evalHom, AddMonoidAlgebra.lift_single]
    simp
  rw [h1, char_norm, one_mul]

theorem shiftPoly_height (m₁ m₂ : Index s) (A B : Laurent (Index s)) :
    height (shiftPoly m₁ A) (shiftPoly m₂ B) = height A B := by
  unfold height joint
  congr 1; funext x
  rw [shiftPoly_norm_eval, shiftPoly_norm_eval]

theorem shiftPoly_coprime {A B : Laurent (Index s)} (h : IsRelPrime A B) (m₁ m₂ : Index s) :
    IsRelPrime (shiftPoly m₁ A) (shiftPoly m₂ B) := by
  intro d hdA hdB
  have hA : d ∣ A := by
    have := mul_dvd_mul_left (AddMonoidAlgebra.single (-m₁) (1 : ℤ)) hdA
    have hu : AddMonoidAlgebra.single (-m₁) (1 : ℤ) * shiftPoly m₁ A = A := by
      unfold shiftPoly
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
      exact one_mul A
    rw [hu] at this
    exact dvd_trans (dvd_mul_left d _) this
  have hB : d ∣ B := by
    have := mul_dvd_mul_left (AddMonoidAlgebra.single (-m₂) (1 : ℤ)) hdB
    have hu : AddMonoidAlgebra.single (-m₂) (1 : ℤ) * shiftPoly m₂ B = B := by
      unfold shiftPoly
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
      exact one_mul B
    rw [hu] at this
    exact dvd_trans (dvd_mul_left d _) this
  exact h hA hB

theorem index_basis_sum (u : Index s) :
    u = ∑ k : Fin s, (ofLex u k) • toLex (Pi.single k (1 : ℤ)) := by
  apply ofLex.injective
  ext k
  have hof : ∀ (S : Finset (Fin s)) (f : Fin s → Index s),
      ofLex (∑ i ∈ S, f i) k = ∑ i ∈ S, ofLex (f i) k := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons a t ha ih => rw [sum_cons, sum_cons]; exact congrArg (ofLex (f a) k + ·) ih
  rw [hof]
  rw [Finset.sum_eq_single k]
  · change ofLex u k = ofLex u k * (Pi.single k (1 : ℤ) : Fin s → ℤ) k
    simp
  · intro j _ hj
    change ofLex u j * (Pi.single j (1 : ℤ) : Fin s → ℤ) k = 0
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hk; exact (hk (mem_univ k)).elim

/-- Dual torus automorphism induced by an additive automorphism `e` of `Index s`. -/
def dualTorus (e : Index s ≃+ Index s) : Torus s →+ Torus s where
  toFun x i := ∑ j : Fin s, (ofLex (e (toLex (Pi.single i 1))) j) • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, sum_add_distrib]

theorem dualTorus_cont (e : Index s ≃+ Index s) : Continuous (dualTorus e) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : Torus s => ∑ j : Fin s, (ofLex (e (toLex (Pi.single i 1))) j) • x j)
  fun_prop

theorem dualTorus_comp (e₁ e₂ : Index s ≃+ Index s) (x : Torus s) :
    dualTorus (e₁.trans e₂) x = dualTorus e₁ (dualTorus e₂ x) := by
  ext i
  simp only [dualTorus, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.trans_apply]
  have h1 : ∀ u : Index s, ∀ j : Fin s,
      ofLex (e₂ u) j = ∑ k : Fin s, ofLex u k * ofLex (e₂ (toLex (Pi.single k 1))) j := by
    intro u j
    conv_lhs => rw [index_basis_sum u, map_sum]
    have hof : ∀ (S : Finset (Fin s)) (f : Fin s → Index s),
        ofLex (∑ a ∈ S, f a) j = ∑ a ∈ S, ofLex (f a) j := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a t ha ih => rw [sum_cons, sum_cons]; exact congrArg (ofLex (f a) j + ·) ih
    rw [hof]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul]
    rfl
  simp_rw [h1 (e₁ (toLex (Pi.single i 1))), sum_smul, smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem dualTorus_refl (x : Torus s) : dualTorus (AddEquiv.refl (Index s)) x = x := by
  ext i
  simp only [dualTorus, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.refl_apply, ofLex_toLex]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact (hi (mem_univ i)).elim

def dualTorusEquiv (e : Index s ≃+ Index s) : Torus s ≃+ Torus s where
  toFun := dualTorus e
  invFun := dualTorus e.symm
  left_inv x := by rw [← dualTorus_comp]; simpa using dualTorus_refl x
  right_inv x := by rw [← dualTorus_comp]; simpa using dualTorus_refl x
  map_add' := (dualTorus e).map_add'

theorem dualTorusEquiv_mp (e : Index s ≃+ Index s) :
    MeasurePreserving (dualTorusEquiv e) (volume : Measure (Torus s)) volume := by
  let g := dualTorusEquiv e
  have hcont : Continuous g := dualTorus_cont e
  have hmeas : Measurable g := hcont.measurable
  refine ⟨hmeas, ?_⟩
  let μ' : Measure (Torus s) := Measure.map g volume
  have hprob : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hinv : Measure.IsAddLeftInvariant μ' := by
    constructor
    intro a
    change Measure.map (a + ·) (Measure.map g volume) = Measure.map g volume
    rw [Measure.map_map (continuous_const_add a).measurable hmeas]
    have hcomp : ((a + ·) ∘ g) = (g ∘ (g.symm a + ·)) := by
      funext x; simp [Function.comp_apply, map_add]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_add (g.symm a)).measurable,
      (measurePreserving_add_left volume (g.symm a)).map_eq]
  have heq : μ' = Measure.addHaarScalarFactor μ' volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  have hc1 : Measure.addHaarScalarFactor μ' volume = 1 := by
    have h1 : μ' Set.univ = 1 := measure_univ
    rw [heq, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_eq_one.mp h1
  change μ' = volume
  rw [heq, hc1, one_smul]

theorem charF_dual (e : Index s ≃+ Index s) (m : Index s) (x : Torus s) :
    charF (e m) x = charF m (dualTorus e x) := by
  have hchar : ∀ (a : ℤ) (v : Index s) (y : Torus s), charF (a • v) y = (charF v y) ^ a := by
    intro a v y
    simp only [charF, mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply]
    rw [← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro j _
    change (((a * ofLex v j) • y j : UnitAddCircle).toCircle : ℂ) = _
    rw [← Circle.coe_zpow, ← AddCircle.toCircle_zsmul, mul_smul, smul_comm]
  have hsum : ∀ (S : Finset (Fin s)) (f : Fin s → Index s) (y : Torus s),
      charF (∑ i ∈ S, f i) y = ∏ i ∈ S, charF (f i) y := by
    intro S f y
    induction S using Finset.cons_induction with
    | empty => simp [char_zero]
    | cons a t ha ih => rw [sum_cons, char_add, prod_cons, ih]
  have htoCircleSum : ∀ (S : Finset (Fin s)) (f : Fin s → UnitAddCircle),
      ((∑ j ∈ S, f j).toCircle : ℂ) = ∏ j ∈ S, ((f j).toCircle : ℂ) := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp [AddCircle.toCircle_zero]
    | cons a t ha ih =>
      rw [sum_cons, prod_cons, AddCircle.toCircle_add, Circle.coe_mul, ih]
  have hbasis : ∀ (i : Fin s), charF (e (toLex (Pi.single i 1))) x =
      charF (toLex (Pi.single i 1)) (dualTorus e x) := by
    intro i
    simp only [charF, mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, dualTorus,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    symm
    rw [Finset.prod_eq_single i]
    · simp only [ofLex_toLex, Pi.single_eq_same, one_zsmul]
      exact htoCircleSum univ (fun j => ofLex (e (toLex (Pi.single i 1))) j • x j)
    · intro j _ hj
      simp only [ofLex_toLex, Pi.single_eq_of_ne hj, zero_zsmul, AddCircle.toCircle_zero,
        Circle.coe_one]
    · intro hi; exact (hi (mem_univ i)).elim
  conv_lhs => rw [index_basis_sum m, map_sum, hsum]
  conv_rhs => rw [index_basis_sum m, hsum]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zsmul, hchar, hchar, hbasis]

def mapLaurent (e : Index s ≃+ Index s) : Laurent (Index s) →+* Laurent (Index s) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ e.toAddMonoidHom

theorem mapLaurent_eval (e : Index s ≃+ Index s) (P : Laurent (Index s)) (x : Torus s) :
    torusEval (mapLaurent e P) x = torusEval P (dualTorus e x) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [mapLaurent, torusEval]
  | add p q hp hq =>
    rw [map_add]
    have hadd : ∀ (A B : Laurent (Index s)) (y : Torus s),
        torusEval (A + B) y = torusEval A y + torusEval B y := by
      intro A B y
      rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_add]
    rw [hadd, hadd, hp, hq]
  | single m r =>
    have hsing : ∀ (v : Index s) (a : ℤ) (y : Torus s),
        torusEval (AddMonoidAlgebra.single v a) y = (a : ℂ) * charF v y := by
      intro v a y
      rw [← evalHom_apply, evalHom, AddMonoidAlgebra.lift_single]
      simp
    have hmap : mapLaurent e (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (e m) r :=
      AddMonoidAlgebra.mapDomain_single
    rw [hmap, hsing, hsing, charF_dual]

theorem mapLaurent_height (e : Index s ≃+ Index s) (A B : Laurent (Index s)) :
    height (mapLaurent e A) (mapLaurent e B) = height A B := by
  unfold height joint
  simp_rw [mapLaurent_eval]
  let gH : Torus s ≃ₜ Torus s :=
    { toEquiv := (dualTorusEquiv e).toEquiv
      continuous_toFun := dualTorus_cont e
      continuous_invFun := dualTorus_cont e.symm }
  exact (dualTorusEquiv_mp e).integral_comp gH.measurableEmbedding
    (fun y => log (max ‖torusEval A y‖ ‖torusEval B y‖))

theorem mapLaurent_symm_cancel (e : Index s ≃+ Index s) (P : Laurent (Index s)) :
    mapLaurent e.symm (mapLaurent e P) = P := by
  have hc := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) e.symm.toAddMonoidHom e.toAddMonoidHom
  have hid : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id _ := by
    ext x; simp
  rw [hid] at hc
  simpa [mapLaurent] using (DFunLike.congr_fun hc P).symm

theorem mapLaurent_cancel_symm (e : Index s ≃+ Index s) (P : Laurent (Index s)) :
    mapLaurent e (mapLaurent e.symm P) = P := by
  have hc := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) e.toAddMonoidHom e.symm.toAddMonoidHom
  have hid : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id _ := by
    ext x; simp
  rw [hid] at hc
  simpa [mapLaurent] using (DFunLike.congr_fun hc P).symm

theorem mapLaurent_coeff (e : Index s ≃+ Index s) (P : Laurent (Index s)) (m : Index s) :
    (mapLaurent e P).coeff (e m) = P.coeff m := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [mapLaurent]
  | add p q hp hq =>
    rw [map_add]
    change (mapLaurent e p).coeff (e m) + (mapLaurent e q).coeff (e m) = p.coeff m + q.coeff m
    rw [hp, hq]
  | single u r =>
    have hmap : mapLaurent e (AddMonoidAlgebra.single u r) = AddMonoidAlgebra.single (e u) r :=
      AddMonoidAlgebra.mapDomain_single
    rw [hmap, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : u = m
    · subst h; simp
    · rw [ite_eq_right (fun heq => h (e.injective heq.symm)), ite_eq_right (Ne.symm h)]

theorem mapLaurent_coprime (e : Index s ≃+ Index s) {A B : Laurent (Index s)} (h : IsRelPrime A B) :
    IsRelPrime (mapLaurent e A) (mapLaurent e B) := by
  intro d hdA hdB
  have h1 : mapLaurent e.symm d ∣ A := by
    rw [← mapLaurent_symm_cancel e A]
    exact map_dvd (mapLaurent e.symm) hdA
  have h2 : mapLaurent e.symm d ∣ B := by
    rw [← mapLaurent_symm_cancel e B]
    exact map_dvd (mapLaurent e.symm) hdB
  have hu := (h h1 h2).map (mapLaurent e)
  rwa [mapLaurent_cancel_symm] at hu

def ratEquiv (e : Index s ≃+ Index s) : (Fin s → ℚ) ≃ₗ[ℚ] (Fin s → ℚ) := by
  let f : (Fin s → ℚ) →ₗ[ℚ] (Fin s → ℚ) :=
    { toFun := fun v j => ∑ i : Fin s, v i * (ofLex (e (toLex (Pi.single i 1))) j : ℚ)
      map_add' := fun u v => by ext j; simp [add_mul, sum_add_distrib]
      map_smul' := fun c v => by ext j; simp [mul_assoc, mul_sum] }
  let g : (Fin s → ℚ) →ₗ[ℚ] (Fin s → ℚ) :=
    { toFun := fun v j => ∑ i : Fin s, v i * (ofLex (e.symm (toLex (Pi.single i 1))) j : ℚ)
      map_add' := fun u v => by ext j; simp [add_mul, sum_add_distrib]
      map_smul' := fun c v => by ext j; simp [mul_assoc, mul_sum] }
  have hcomp : ∀ (e₁ e₂ : Index s ≃+ Index s) (v : Fin s → ℚ) (j : Fin s),
      ∑ k : Fin s, (∑ i : Fin s, v i * (ofLex (e₁ (toLex (Pi.single i 1))) k : ℚ)) *
        (ofLex (e₂ (toLex (Pi.single k 1))) j : ℚ) =
      ∑ i : Fin s, v i * (ofLex (e₂ (e₁ (toLex (Pi.single i 1)))) j : ℚ) := by
    intro e₁ e₂ v j
    simp_rw [sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sum]
    congr 1
    have h1 : ofLex (e₂ (e₁ (toLex (Pi.single i 1)))) j =
        ∑ k : Fin s, ofLex (e₁ (toLex (Pi.single i 1))) k * ofLex (e₂ (toLex (Pi.single k 1))) j := by
      conv_lhs => rw [index_basis_sum (e₁ (toLex (Pi.single i 1))), map_sum]
      have hof : ∀ (S : Finset (Fin s)) (fn : Fin s → Index s),
          ofLex (∑ a ∈ S, fn a) j = ∑ a ∈ S, ofLex (fn a) j := by
        intro S fn
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons a t ha ih => rw [sum_cons, sum_cons]; exact congrArg (ofLex (fn a) j + ·) ih
      rw [hof]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_zsmul]
      rfl
    rw [h1]; push_cast; rfl
  exact LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun v => funext fun j => by
      have h := hcomp e.symm e v j
      simp only [AddEquiv.apply_symm_apply, ofLex_toLex] at h
      change ∑ k, (∑ i, v i * (ofLex (e.symm (toLex (Pi.single i 1))) k : ℚ)) *
        (ofLex (e (toLex (Pi.single k 1))) j : ℚ) = v j
      rw [h, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro hj; exact (hj (mem_univ j)).elim)
    (LinearMap.ext fun v => funext fun j => by
      have h := hcomp e e.symm v j
      simp only [AddEquiv.symm_apply_apply, ofLex_toLex] at h
      change ∑ k, (∑ i, v i * (ofLex (e (toLex (Pi.single i 1))) k : ℚ)) *
        (ofLex (e.symm (toLex (Pi.single k 1))) j : ℚ) = v j
      rw [h, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro hj; exact (hj (mem_univ j)).elim)

theorem ratEquiv_toRat (e : Index s ≃+ Index s) (v : Index s) :
    ratEquiv e (toRat v) = toRat (e v) := by
  ext j
  simp only [ratEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk, toRat]
  have h1 : ofLex (e v) j = ∑ i : Fin s, ofLex v i * ofLex (e (toLex (Pi.single i 1))) j := by
    conv_lhs => rw [index_basis_sum v, map_sum]
    have hof : ∀ (S : Finset (Fin s)) (fn : Fin s → Index s),
        ofLex (∑ a ∈ S, fn a) j = ∑ a ∈ S, ofLex (fn a) j := by
      intro S fn
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a t ha ih => rw [sum_cons, sum_cons]; exact congrArg (ofLex (fn a) j + ·) ih
    rw [hof]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    rfl
  rw [h1]; push_cast; rfl

theorem mapLaurent_diffSpace (e : Index s ≃+ Index s) (P : Laurent (Index s)) :
    diffSpace (mapLaurent e P) = (diffSpace P).map (ratEquiv e).toLinearMap := by
  unfold diffSpace
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hu' : e.symm u ∈ P.coeff.support := by
      rw [Finsupp.mem_support_iff] at hu ⊢
      rwa [← mapLaurent_coeff e P (e.symm u), AddEquiv.apply_symm_apply]
    have hv' : e.symm v ∈ P.coeff.support := by
      rw [Finsupp.mem_support_iff] at hv ⊢
      rwa [← mapLaurent_coeff e P (e.symm v), AddEquiv.apply_symm_apply]
    refine ⟨toRat (e.symm u) - toRat (e.symm v), ⟨e.symm u, hu', e.symm v, hv', rfl⟩, ?_⟩
    simp [map_sub, ratEquiv_toRat]
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    have hu' : e u ∈ (mapLaurent e P).coeff.support := by
      rw [Finsupp.mem_support_iff] at hu ⊢
      rwa [mapLaurent_coeff]
    have hv' : e v ∈ (mapLaurent e P).coeff.support := by
      rw [Finsupp.mem_support_iff] at hv ⊢
      rwa [mapLaurent_coeff]
    exact ⟨e u, hu', e v, hv', by simp [map_sub, ratEquiv_toRat]⟩

theorem mapLaurent_jointDim (e : Index s ≃+ Index s) (A B : Laurent (Index s)) :
    jointDim (mapLaurent e A) (mapLaurent e B) = jointDim A B := by
  unfold jointDim
  rw [mapLaurent_diffSpace, mapLaurent_diffSpace, ← Submodule.map_sup]
  exact LinearEquiv.finrank_map_eq (ratEquiv e) _

/-- For `s = n + 1` and base `N : ℤ`, the unimodular automorphism sending coordinate 0 to
`∑ i, N^(n - i) * x_i` and coordinate `j + 1` to `x_j`. -/
def gradeEquiv (n : ℕ) (N : ℤ) : Index (n + 1) ≃+ Index (n + 1) where
  toFun x := toLex (fun j : Fin (n + 1) =>
    if h : j.1 = 0 then ∑ i : Fin (n + 1), N ^ (n - i.1) * ofLex x i
    else ofLex x ⟨j.1 - 1, by omega⟩)
  invFun y := toLex (fun i : Fin (n + 1) =>
    if h : i.1 < n then ofLex y ⟨i.1 + 1, by omega⟩
    else ofLex y 0 - ∑ k : Fin n, N ^ (n - k.1) * ofLex y ⟨k.1 + 1, by omega⟩)
  left_inv x := by
    apply ofLex.injective; ext i
    dsimp only [ofLex_toLex]
    by_cases hi : i.1 < n
    · rw [dite_eq_left hi, dite_eq_right (by omega)]
      congr 1
    · rw [dite_eq_right hi]
      simp only [Fin.val_zero, ↓reduceDIte]
      have hil : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      subst hil
      have hterm : ∑ k : Fin n, N ^ (n - k.1) *
          (if h : k.1 + 1 = 0 then ∑ j : Fin (n + 1), N ^ (n - j.1) * ofLex x j
           else ofLex x ⟨k.1 + 1 - 1, by omega⟩) =
          ∑ k : Fin n, N ^ (n - k.1) * ofLex x k.castSucc := by
        apply Finset.sum_congr rfl
        intro k _
        rw [dite_eq_right (by omega)]
        congr 2
      rw [hterm, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.val_castSucc]
      ring
  right_inv y := by
    apply ofLex.injective; ext j
    dsimp only [ofLex_toLex]
    by_cases hj : j.1 = 0
    · rw [dite_eq_left hj]
      have hj0 : j = 0 := Fin.ext hj
      subst hj0
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.val_castSucc]
      rw [dite_eq_right (by omega)]
      have hterm : ∑ k : Fin n, N ^ (n - k.1) *
          (if h : k.1 < n then ofLex y ⟨k.1 + 1, by omega⟩
           else ofLex y 0 - ∑ m : Fin n, N ^ (n - m.1) * ofLex y ⟨m.1 + 1, by omega⟩) =
          ∑ k : Fin n, N ^ (n - k.1) * ofLex y ⟨k.1 + 1, by omega⟩ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [dite_eq_left k.2]
      rw [hterm]
      ring
    · rw [dite_eq_right hj, dite_eq_left (by omega)]
      have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
      rw [hjeq]
  map_add' x y := by
    apply ofLex.injective; ext j
    change (if h : j.1 = 0 then ∑ i : Fin (n + 1), N ^ (n - i.1) * ofLex (x + y) i
      else ofLex (x + y) ⟨j.1 - 1, by omega⟩) =
      (if h : j.1 = 0 then ∑ i : Fin (n + 1), N ^ (n - i.1) * ofLex x i
        else ofLex x ⟨j.1 - 1, by omega⟩) +
      (if h : j.1 = 0 then ∑ i : Fin (n + 1), N ^ (n - i.1) * ofLex y i
        else ofLex y ⟨j.1 - 1, by omega⟩)
    by_cases hj : j.1 = 0
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
      change ∑ i : Fin (n + 1), N ^ (n - i.1) * (ofLex x i + ofLex y i) = _
      simp [mul_add, sum_add_distrib]
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]
      rfl

/-- If `x >_lex 0` and all coordinates have `|x_i| < M` with `N = 2*M + 1`, then `(gradeEquiv n N x) 0 > 0`. -/
theorem gradeEquiv_pos {n : ℕ} {M : ℤ} (hM : 1 ≤ M) {x : Index (n + 1)} (hx : 0 < x)
    (hb : ∀ i : Fin (n + 1), |ofLex x i| < M) :
    0 < ofLex (gradeEquiv n (2 * M + 1) x) 0 := by
  simp only [gradeEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, ofLex_toLex, Fin.val_zero, ↓reduceDIte]
  obtain ⟨k, hlt, hxk⟩ := hx
  have hk1 : 1 ≤ ofLex x k := by
    have : (0 : ℤ) < ofLex x k := hxk
    omega
  set N : ℤ := 2 * M + 1
  have hgeom : ∀ m : ℕ, (N - 1) * (∑ j ∈ range m, N ^ j) = N ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have htail : -(N ^ (n - k.1) - 1) ≤ 2 * ∑ i ∈ univ.filter (fun i : Fin (n + 1) => k < i),
      N ^ (n - i.1) * ofLex x i := by
    have h1 : ∑ i ∈ univ.filter (fun i : Fin (n + 1) => k < i), -(2 * M * N ^ (n - i.1)) ≤
        2 * ∑ i ∈ univ.filter (fun i : Fin (n + 1) => k < i), N ^ (n - i.1) * ofLex x i := by
      rw [mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi := (abs_lt.mp (hb i)).1
      have hpow : (0 : ℤ) ≤ N ^ (n - i.1) := pow_nonneg (by omega) _
      nlinarith
    have h2 : ∑ i ∈ univ.filter (fun i : Fin (n + 1) => k < i), N ^ (n - i.1) =
        ∑ j ∈ range (n - k.1), N ^ j := by
      apply Finset.sum_nbij (fun i => n - i.1)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact mem_coe.mpr (mem_range.mpr (by omega))
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hi₁ hi₂
        have h1 : i₁.1 ≤ n := by omega
        have h2 : i₂.1 ≤ n := by omega
        have heq' : n - i₁.1 = n - i₂.1 := heq
        ext; omega
      · intro j hj
        simp only [mem_coe, mem_range] at hj
        refine ⟨⟨n - j, by omega⟩, ?_, by simp; omega⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.lt_def]
        omega
      · intro _ _; rfl
    have h3 : ∑ i ∈ univ.filter (fun i : Fin (n + 1) => k < i), -(2 * M * N ^ (n - i.1)) =
        -(N ^ (n - k.1) - 1) := by
      rw [sum_neg_distrib, ← mul_sum, h2]
      have hN1 : N - 1 = 2 * M := by omega
      rw [← hN1, hgeom]
    linarith
  have hsplit : ∑ i : Fin (n + 1), N ^ (n - i.1) * ofLex x i =
      N ^ (n - k.1) * ofLex x k +
      ∑ i ∈ univ.filter (fun i : Fin (n + 1) => k < i), N ^ (n - i.1) * ofLex x i := by
    have hpart : (univ : Finset (Fin (n + 1))) =
        (univ.filter (fun i => i < k)) ∪ ({k} ∪ univ.filter (fun i => k < i)) := by
      ext i
      simp only [mem_univ, mem_union, mem_filter, mem_singleton, true_and, true_iff]
      rcases lt_trichotomy i k with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    conv_lhs => rw [hpart]
    rw [sum_union, sum_union, sum_singleton]
    · have hzero : ∑ i ∈ univ.filter (fun i : Fin (n + 1) => i < k), N ^ (n - i.1) * ofLex x i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        have := hlt i hi
        change (0 : ℤ) = ofLex x i at this
        rw [← this, mul_zero]
      rw [hzero, zero_add]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [mem_singleton, mem_filter, mem_univ, true_and] at hi1 hi2
      subst hi1; exact lt_irrefl _ hi2
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hi1 hi2
      rcases hi2 with rfl | h2
      · exact lt_irrefl _ hi1
      · exact lt_asymm hi1 h2
  have hpow : (1 : ℤ) ≤ N ^ (n - k.1) := one_le_pow₀ (by omega)
  have hlead : N ^ (n - k.1) ≤ N ^ (n - k.1) * ofLex x k :=
    le_mul_of_one_le_right (by omega) hk1
  omega

end Manuscript.D26
