module

public import Boyd.Differential.TraceAndNorm

@[expose] public section

/-!
# Logarithmic derivatives of rational functions
-/

noncomputable section

namespace Manuscript.D26

open Polynomial MvPolynomial PowerSeries Filter Finset BigOperators
open scoped Matrix IntermediateField

section Rosenlicht

lemma mul_deriv_div {R F : Type*} [Field R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp [ha, hb]
  ring

lemma div_deriv_div {R F : Type*} [Field R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  have h2 : b * D (a / b) = D a - (a / b) * D b := by
    have h1 : D (a / b * b) = D a := congrArg D (div_mul_cancel₀ a hb)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h1
    linear_combination h1
  rw [div_div_eq_mul_div, mul_comm (D (a / b)) b, h2]
  field_simp [ha, hb]

lemma pow_deriv_div {R F : Type*} [Field R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a : F) (k : ℕ) (ha : a ≠ 0) :
    D (a ^ k) / (a ^ k) = (k : F) * (D a / a) := by
  induction k with
  | zero => simp [D.map_one_eq_zero]
  | succ k ih =>
    have hak : a ^ k ≠ 0 := pow_ne_zero k ha
    rw [pow_succ, mul_deriv_div D (a ^ k) a hak ha, ih]
    push_cast; ring

lemma zpow_deriv_div {R F : Type*} [Field R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a : F) (z : ℤ) (ha : a ≠ 0) :
    D (a ^ z) / (a ^ z) = (z : F) * (D a / a) := by
  cases z with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using pow_deriv_div D a k ha
  | negSucc k =>
    have hk : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha
    rw [zpow_negSucc, inv_eq_one_div, div_deriv_div D 1 (a ^ (k + 1)) one_ne_zero hk,
      D.map_one_eq_zero, zero_div, zero_sub, pow_deriv_div D a (k + 1) ha]
    push_cast; ring

lemma prod_deriv_div {R F ι : Type*} [Field R] [Field F] [Algebra R F]
    (D : Derivation R F F) (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [D.map_one_eq_zero]
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, mul_deriv_div D _ _ ha0 hprod0, ih hs0, Finset.sum_insert ha]

/-- Order of vanishing at `0` for `RatFunc K₀`. -/
def ratFuncOrd0 {K₀ : Type*} [Field K₀] (f : RatFunc K₀) : ℤ :=
  (f.num.rootMultiplicity 0 : ℤ) - (f.denom.rootMultiplicity 0 : ℤ)

lemma ratFunc_eq_X_pow_mul_div {K₀ : Type*} [Field K₀] (f : RatFunc K₀) (hf : f ≠ 0) :
    ∃ (ka kb : ℕ) (A B : K₀[X]), A.eval 0 ≠ 0 ∧ B.eval 0 ≠ 0 ∧
      (ka : ℤ) - (kb : ℤ) = ratFuncOrd0 f ∧
      f = algebraMap K₀[X] (RatFunc K₀) (Polynomial.X ^ ka * A) /
          algebraMap K₀[X] (RatFunc K₀) (Polynomial.X ^ kb * B) := by
  have hnum0 : f.num ≠ 0 := by
    intro h0
    apply hf
    rw [← RatFunc.num_div_denom f, h0, map_zero, zero_div]
  have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  obtain ⟨A, hA_eq, hA_ndvd⟩ := f.num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hnum0 0
  obtain ⟨B, hB_eq, hB_ndvd⟩ := f.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hden0 0
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at hA_ndvd hB_ndvd
  have hA0 : A.eval 0 ≠ 0 := fun h => hA_ndvd (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h)
  have hB0 : B.eval 0 ≠ 0 := fun h => hB_ndvd (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h)
  refine ⟨f.num.rootMultiplicity 0, f.denom.rootMultiplicity 0, A, B, hA0, hB0, rfl, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom f]
  conv_lhs => rw [hA_eq, hB_eq]
  simp only [map_zero, sub_zero]

lemma ratFuncOrd0_X_pow {K₀ : Type*} [Field K₀] (d : ℕ) :
    ratFuncOrd0 (algebraMap K₀[X] (RatFunc K₀) (Polynomial.X ^ d)) = (d : ℤ) := by
  simp only [ratFuncOrd0, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  have hX0 : (Polynomial.X : K₀[X]) = Polynomial.X - Polynomial.C 0 := by simp
  have h1 : (1 : K₀[X]).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp)
  rw [hX0, Polynomial.rootMultiplicity_X_sub_C_pow, h1]
  simp

lemma ratFuncOrd0_mul {K₀ : Type*} [Field K₀] {f g : RatFunc K₀} (hf : f ≠ 0) (hg : g ≠ 0) :
    ratFuncOrd0 (f * g) = ratFuncOrd0 f + ratFuncOrd0 g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hnum_f : f.num ≠ 0 := fun h0 => hf (by rw [← RatFunc.num_div_denom f, h0, map_zero, zero_div])
  have hnum_g : g.num ≠ 0 := fun h0 => hg (by rw [← RatFunc.num_div_denom g, h0, map_zero, zero_div])
  have hnum_fg : (f * g).num ≠ 0 := fun h0 =>
    hfg (by rw [← RatFunc.num_div_denom (f * g), h0, map_zero, zero_div])
  have hden_f : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hden_g : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hden_fg : (f * g).denom ≠ 0 := RatFunc.denom_ne_zero (f * g)
  have hpoly : (f * g).num * f.denom * g.denom = (f * g).denom * f.num * g.num := by
    apply IsFractionRing.injective K₀[X] (RatFunc K₀)
    simp only [map_mul]
    have hf' := RatFunc.num_div_denom f
    have hg' := RatFunc.num_div_denom g
    have hfg' := RatFunc.num_div_denom (f * g)
    have hdf : algebraMap K₀[X] (RatFunc K₀) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden_f
    have hdg : algebraMap K₀[X] (RatFunc K₀) g.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden_g
    have hdfg : algebraMap K₀[X] (RatFunc K₀) (f * g).denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden_fg
    have h1 : algebraMap K₀[X] (RatFunc K₀) f.num = f * algebraMap K₀[X] (RatFunc K₀) f.denom :=
      (div_eq_iff hdf).mp hf'
    have h2 : algebraMap K₀[X] (RatFunc K₀) g.num = g * algebraMap K₀[X] (RatFunc K₀) g.denom :=
      (div_eq_iff hdg).mp hg'
    have h12 : algebraMap K₀[X] (RatFunc K₀) (f * g).num =
        (f * g) * algebraMap K₀[X] (RatFunc K₀) (f * g).denom :=
      (div_eq_iff hdfg).mp hfg'
    rw [h12, h1, h2]
    ring
  have hr := congrArg (Polynomial.rootMultiplicity 0) hpoly
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hnum_fg hden_f) hden_g),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hnum_fg hden_f),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hden_fg hnum_f) hnum_g),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hden_fg hnum_f)] at hr
  simp only [ratFuncOrd0]
  omega

lemma ratFuncOrd0_inv {K₀ : Type*} [Field K₀] {f : RatFunc K₀} (hf : f ≠ 0) :
    ratFuncOrd0 f⁻¹ = -ratFuncOrd0 f := by
  have h1 : ratFuncOrd0 (f * f⁻¹) = ratFuncOrd0 f + ratFuncOrd0 f⁻¹ :=
    ratFuncOrd0_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h1
  have hone : ratFuncOrd0 (1 : RatFunc K₀) = 0 := by
    simp [ratFuncOrd0, RatFunc.num_one, RatFunc.denom_one]
  linarith

lemma ratFuncOrd0_zpow {K₀ : Type*} [Field K₀] {f : RatFunc K₀} (hf : f ≠ 0) (z : ℤ) :
    ratFuncOrd0 (f ^ z) = z * ratFuncOrd0 f := by
  cases z with
  | ofNat k =>
    induction k with
    | zero =>
      simp only [Int.ofNat_eq_natCast]
      simp [ratFuncOrd0, RatFunc.num_one, RatFunc.denom_one]
    | succ k ih =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast] at ih ⊢
      rw [pow_succ, ratFuncOrd0_mul (pow_ne_zero k hf) hf, ih]
      push_cast; ring
  | negSucc k =>
    rw [zpow_negSucc, ratFuncOrd0_inv (pow_ne_zero _ hf)]
    have hp : ratFuncOrd0 (f ^ (k + 1)) = ((k + 1 : ℕ) : ℤ) * ratFuncOrd0 f := by
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using by
        induction k + 1 with
        | zero => simp [ratFuncOrd0, RatFunc.num_one, RatFunc.denom_one]
        | succ m ihm => rw [pow_succ, ratFuncOrd0_mul (pow_ne_zero m hf) hf, ihm]; push_cast; ring
    rw [hp, Int.negSucc_eq]
    push_cast; ring

lemma ratFuncOrd0_prod {K₀ : Type*} [Field K₀] {ι : Type*} (s : Finset ι)
    (f : ι → RatFunc K₀) (hf : ∀ i ∈ s, f i ≠ 0) :
    ratFuncOrd0 (∏ i ∈ s, f i) = ∑ i ∈ s, ratFuncOrd0 (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simp [ratFuncOrd0, RatFunc.num_one, RatFunc.denom_one]
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, ratFuncOrd0_mul ha0 hprod0, ih hs0, Finset.sum_insert ha]

/-- Rosenlicht's 1-variable residue lemma at `X = 0` in `RatFunc K₀`. -/
lemma ratFunc_rosenlicht {K₀ : Type*} [Field K₀] [CharZero K₀] {n : ℕ}
    (u : Fin n → RatFunc K₀) (hu : ∀ j, u j ≠ 0) (c : Fin n → K₀) (w : RatFunc K₀)
    (heq : ∑ j : Fin n, algebraMap K₀ (RatFunc K₀) (c j) * (ratFuncDeriv K₀ (u j) / u j) =
      ratFuncDeriv K₀ w) :
    ∑ j : Fin n, c j * (ratFuncOrd0 (u j) : K₀) = 0 := by
  let iR : K₀[X] →+* RatFunc K₀ := algebraMap K₀[X] (RatFunc K₀)
  have hiR : Function.Injective iR := IsFractionRing.injective K₀[X] (RatFunc K₀)
  choose ka kb A B hA0 hB0 hord huf using fun j => ratFunc_eq_X_pow_mul_div (u j) (hu j)
  let kw := w.denom.rootMultiplicity 0
  obtain ⟨Hw, hHw_eq, hHw_ndvd⟩ :=
    w.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (RatFunc.denom_ne_zero w) 0
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at hHw_ndvd
  have hHw0 : Hw.eval 0 ≠ 0 := fun h =>
    hHw_ndvd (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h)
  let G : K₀[X] := w.num
  have hw_eq : w = iR G / (iR (Polynomial.X ^ kw) * iR Hw) := by
    conv_lhs => rw [← RatFunc.num_div_denom w]
    rw [hHw_eq, map_zero, sub_zero, map_mul]
  have hG0_of_pos : 0 < kw → G.eval 0 ≠ 0 := by
    intro hpos hG0
    have hXdvd_num : Polynomial.X ∣ G := Polynomial.X_dvd_iff.mpr (by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hG0)
    have hXdvd_den : Polynomial.X ∣ w.denom := by
      rw [hHw_eq, map_zero, sub_zero]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
    have hcop := RatFunc.isCoprime_num_denom w
    exact Polynomial.not_isUnit_X (hcop.isUnit_of_dvd' hXdvd_num hXdvd_den)
  have hX : iR Polynomial.X ≠ 0 := (map_ne_zero_iff iR hiR).mpr Polynomial.X_ne_zero
  have hAj : ∀ j, iR (A j) ≠ 0 := fun j => (map_ne_zero_iff iR hiR).mpr (fun h => hA0 j (by simp [h]))
  have hBj : ∀ j, iR (B j) ≠ 0 := fun j => (map_ne_zero_iff iR hiR).mpr (fun h => hB0 j (by simp [h]))
  have hHw_ne : iR Hw ≠ 0 := (map_ne_zero_iff iR hiR).mpr (fun h => hHw0 (by simp [h]))
  have hderiv_u : ∀ j : Fin n, ratFuncDeriv K₀ (u j) / u j =
      ((ka j : K₀[X]) - (kb j : K₀[X]) |> iR) / iR Polynomial.X +
      iR (Polynomial.derivative (A j) * B j - A j * Polynomial.derivative (B j)) /
        iR (A j * B j) := by
    intro j
    rw [huf j]
    have hu_rew : iR (Polynomial.X ^ ka j * A j) / iR (Polynomial.X ^ kb j * B j) =
        (iR Polynomial.X ^ ka j * iR (A j)) / (iR Polynomial.X ^ kb j * iR (B j)) := by
      simp [map_mul, map_pow]
    rw [hu_rew]
    have hl1 := div_deriv_div (ratFuncDeriv K₀) (iR Polynomial.X ^ ka j * iR (A j))
      (iR Polynomial.X ^ kb j * iR (B j)) (mul_ne_zero (pow_ne_zero _ hX) (hAj j))
      (mul_ne_zero (pow_ne_zero _ hX) (hBj j))
    have hmul_a := mul_deriv_div (ratFuncDeriv K₀) (iR Polynomial.X ^ ka j) (iR (A j))
      (pow_ne_zero _ hX) (hAj j)
    have hmul_b := mul_deriv_div (ratFuncDeriv K₀) (iR Polynomial.X ^ kb j) (iR (B j))
      (pow_ne_zero _ hX) (hBj j)
    have hpow_a := pow_deriv_div (ratFuncDeriv K₀) (iR Polynomial.X) (ka j) hX
    have hpow_b := pow_deriv_div (ratFuncDeriv K₀) (iR Polynomial.X) (kb j) hX
    have hdX : ratFuncDeriv K₀ (iR Polynomial.X) = 1 := by
      rw [ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]
    have hdA : ratFuncDeriv K₀ (iR (A j)) = iR (Polynomial.derivative (A j)) :=
      ratFuncDeriv_algebraMap _
    have hdB : ratFuncDeriv K₀ (iR (B j)) = iR (Polynomial.derivative (B j)) :=
      ratFuncDeriv_algebraMap _
    rw [hl1, hmul_a, hmul_b, hpow_a, hpow_b, hdX, hdA, hdB]
    simp only [map_sub, map_mul, map_natCast]
    field_simp [hX, hAj j, hBj j]
    ring
  let P_AB : K₀[X] := ∏ j : Fin n, (A j * B j)
  have hP_AB0 : P_AB.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by
      rw [Polynomial.eval_mul]; exact mul_ne_zero (hA0 j) (hB0 j)
  let P_j : Fin n → K₀[X] := fun j => ∏ l ∈ Finset.univ.erase j, (A l * B l)
  have hP_j_mul : ∀ j, (A j * B j) * P_j j = P_AB := fun j =>
    Finset.mul_prod_erase Finset.univ (fun l => A l * B l) (Finset.mem_univ j)
  have hM_mul_lhs :
      (∑ j : Fin n, algebraMap K₀ (RatFunc K₀) (c j) * (ratFuncDeriv K₀ (u j) / u j)) *
        iR (Polynomial.X ^ (kw + 1) * Hw ^ 2 * P_AB) =
      iR (Polynomial.X ^ kw * Hw ^ 2 *
        (∑ j : Fin n, Polynomial.C (c j) * (((ka j : K₀[X]) - (kb j : K₀[X])) * P_AB +
          Polynomial.X * ((Polynomial.derivative (A j) * B j -
            A j * Polynomial.derivative (B j)) * P_j j)))) := by
    rw [Finset.sum_mul]
    simp only [map_mul, map_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hderiv_u j]
    have hc_eq : algebraMap K₀ (RatFunc K₀) (c j) = iR (Polynomial.C (c j)) := by
      change algebraMap K₀ (RatFunc K₀) (c j) =
        algebraMap K₀[X] (RatFunc K₀) (Polynomial.C (c j))
      rw [RatFunc.algebraMap_C]
      rfl
    rw [hc_eq]
    have hPm : iR P_AB = iR (A j * B j) * iR (P_j j) := by
      rw [← map_mul, hP_j_mul j]
    simp only [map_add, map_sub, map_mul, map_natCast, pow_succ]
    rw [hPm, map_mul]
    field_simp [hX, hAj j, hBj j]
  have hkw0 : kw = 0 := by
    by_contra hkw_ne
    have hkw_pos : 0 < kw := Nat.pos_of_ne_zero hkw_ne
    obtain ⟨kw', hkw'⟩ : ∃ kw', kw = kw' + 1 := Nat.exists_eq_succ_of_ne_zero hkw_ne
    have hG0 := hG0_of_pos hkw_pos
    have hD_w : ratFuncDeriv K₀ w =
        iR (Polynomial.X * (G.derivative * Hw - G * Hw.derivative) - (kw : K₀[X]) * G * Hw) /
          (iR (Polynomial.X ^ (kw + 1)) * iR (Hw ^ 2)) := by
      rw [hw_eq]
      have hd_quot : ratFuncDeriv K₀ (iR G / (iR (Polynomial.X ^ kw) * iR Hw)) =
          ((iR (Polynomial.X ^ kw) * iR Hw) * ratFuncDeriv K₀ (iR G) -
            iR G * ratFuncDeriv K₀ (iR (Polynomial.X ^ kw) * iR Hw)) /
          ((iR (Polynomial.X ^ kw) * iR Hw) * (iR (Polynomial.X ^ kw) * iR Hw)) := by
        rw [Derivation.leibniz_div]
        simp only [smul_eq_mul, div_eq_mul_inv, sq]
        ring
      rw [hd_quot, (ratFuncDeriv K₀).leibniz, smul_eq_mul, smul_eq_mul,
        ratFuncDeriv_algebraMap, ratFuncDeriv_algebraMap, ratFuncDeriv_algebraMap,
        Polynomial.derivative_X_pow]
      rw [hkw']
      simp only [Nat.add_sub_cancel, pow_succ, map_mul, map_pow, map_sub, map_natCast, iR]
      dsimp only [iR] at hX hHw_ne
      field_simp [hX, hHw_ne]
      ring
    have hM_mul_rhs : ratFuncDeriv K₀ w * iR (Polynomial.X ^ (kw + 1) * Hw ^ 2 * P_AB) =
        iR ((Polynomial.X * (G.derivative * Hw - G * Hw.derivative) - (kw : K₀[X]) * G * Hw) *
          P_AB) := by
      rw [hD_w, map_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _]
      · simp only [map_mul]
      · exact mul_ne_zero (by simpa [map_pow] using pow_ne_zero (kw + 1) hX)
          (by simpa [map_pow] using pow_ne_zero 2 hHw_ne)
    have hpoly_eq := hiR ((hM_mul_lhs.symm.trans (congrArg (· * _) heq)).trans hM_mul_rhs)
    have heval0 := congrArg (Polynomial.eval 0) hpoly_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_natCast, zero_pow hkw_ne, zero_mul, zero_sub] at heval0
    have hprod_ne : -((kw : K₀) * G.eval 0 * Hw.eval 0) * P_AB.eval 0 ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ hG0) hHw0)) hP_AB0
      exact Nat.cast_ne_zero.mpr hkw_ne
    exact hprod_ne heval0.symm
  have hD_w0 : ratFuncDeriv K₀ w =
      iR (G.derivative * Hw - G * Hw.derivative) / iR (Hw ^ 2) := by
    rw [hw_eq, hkw0, pow_zero, map_one, one_mul]
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul, inv_pow, div_eq_mul_inv, iR,
      ratFuncDeriv_algebraMap, map_sub, map_mul, map_pow]
    ring
  have hM_mul_rhs0 : ratFuncDeriv K₀ w * iR (Polynomial.X ^ (kw + 1) * Hw ^ 2 * P_AB) =
      iR (Polynomial.X * (G.derivative * Hw - G * Hw.derivative) * P_AB) := by
    rw [hD_w0, hkw0, zero_add, pow_one, map_mul, map_mul, map_pow]
    simp only [map_mul]
    field_simp [hHw_ne]
  have hpoly_eq := hiR ((hM_mul_lhs.symm.trans (congrArg (· * _) heq)).trans hM_mul_rhs0)
  rw [hkw0, pow_zero, one_mul] at hpoly_eq
  have heval0 := congrArg (Polynomial.eval 0) hpoly_eq
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_natCast,
    zero_mul, add_zero] at heval0
  have hleft_eq : (∑ j : Fin n, c j * (((ka j : K₀) - (kb j : K₀)) * P_AB.eval 0)) =
      (∑ j : Fin n, c j * (ratFuncOrd0 (u j) : K₀)) * P_AB.eval 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hord j]
    push_cast; ring
  have hzero : (∑ j : Fin n, c j * (ratFuncOrd0 (u j) : K₀)) * (Hw.eval 0 ^ 2 * P_AB.eval 0) = 0 := by
    have h0 : Hw.eval 0 ^ 2 * ((∑ j : Fin n, c j * (ratFuncOrd0 (u j) : K₀)) * P_AB.eval 0) = 0 := by
      rw [← hleft_eq]
      exact heval0
    linear_combination h0
  exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero (pow_ne_zero 2 hHw0) hP_AB0)

end Rosenlicht
end Manuscript.D26
