module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace FirstLimit
-- Draft 27, first_limit_second.tex and first_limit_end.tex. Algebraic steps only.

/-- From the two Schwarz-Pick coefficient bounds to the sharp two-branch envelope. -/
theorem sharp_envelope (s c p a δ : ℝ) (v w u r B : ℂ)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : ‖w‖ = a) (hp : p = s*a)
    (hd : δ^2 = 1-a^2) (hv : ‖v‖ ≤ δ)
    (hc2 : c^2 = 1+s^2)
    (hu : ‖u‖ ≤ 1-‖v+w‖^2) (hr : ‖r‖ ≤ 1-‖v-w‖^2)
    (hb : B = 2*(s:ℂ)*(u-r-4*(c:ℂ)*v*w)) :
    (δ ≤ c*a → ‖B‖ ≤ 8*c*p*δ) ∧ (c*a < δ → ‖B‖ ≤ 4*s*(1+p^2)) := by
  have para : ‖v+w‖^2 + ‖v-w‖^2 = 2*(‖v‖^2 + ‖w‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have H : ‖B‖ ≤ 4*s*(δ^2-‖v‖^2 + 2*c*a*‖v‖) := by
    rw [hb, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      Complex.norm_ofNat]
    have H' := norm_sub_le (u-r) (4*(c:ℂ)*v*w)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc, ha] at H'
    have ht : ‖u-r-4*(c:ℂ)*v*w‖ ≤ 2*(δ^2-‖v‖^2 + 2*c*a*‖v‖) := by
      rw [ha] at para
      linarith [norm_sub_le u r]
    linarith [mul_le_mul_of_nonneg_left ht hs]
  constructor
  · intro h
    apply H.trans
    rw [hp]
    have h' := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 2*c*a-δ-‖v‖ by linarith)
    linarith [mul_nonneg hs h']
  · intro _
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hp,hd]
    nlinarith [sq_nonneg (‖v‖-c*a), congrArg (fun z => z*a^2) hc2]

/-- The strictly increasing first branch gives the sharp comparison on a fiber.
The comparison uses the model's equality and its bound δ₀ ≤ 1/2.
The input Schwarz-Pick data are displayed explicitly. -/
theorem fiber_comparison
    (s c p a δ s₀ c₀ a₀ δ₀ : ℝ) (v w u r B : ℂ)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : ‖w‖ = a) (hp : p = s*a)
    (hd : δ^2 = 1-a^2) (hv : ‖v‖ ≤ δ) (hc2 : c^2 = 1+s^2)
    (hu : ‖u‖ ≤ 1-‖v+w‖^2) (hr : ‖r‖ ≤ 1-‖v-w‖^2)
    (hb : B = 2*(s:ℂ)*(u-r-4*(c:ℂ)*v*w))
    (hpos : 0 < p) (h₀ : 0 < s₀) (hp₀ : p = s₀*a₀)
    (hc₀ : 0 ≤ c₀) (hc₂ : c₀^2 = 1+s₀^2)
    (hd₀ : δ₀^2 = 1-a₀^2) (hsmall : δ₀ ≤ 1/2)
    (hmodel : ‖B‖ = 8*c₀*p*δ₀) : s₀ ≤ s := by
  by_contra! h
  have ha₀ : 0 < a₀ := pos_of_mul_pos_right (hp₀ ▸ hpos : 0 < s₀*a₀) h₀.le
  have ha' : a₀ < a := by
    by_contra! hle
    have hl := (mul_le_mul_of_nonneg_left hle hs).trans_lt (mul_lt_mul_of_pos_right h ha₀)
    linarith
  have hd' : δ^2 < δ₀^2 := by nlinarith
  have hc' : 1 ≤ c := by nlinarith [sq_nonneg s]
  have hc'' : c ≤ c₀ := by nlinarith
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hv
  have hδ₀ : 0 ≤ δ₀ := by
    by_contra! hn
    have h1 : 0 < c₀ := by linarith
    have hh := mul_neg_of_pos_of_neg (show 0 < 8*c₀*p by positivity) hn
    linarith [norm_nonneg B]
  have hlt : δ < δ₀ := by nlinarith
  have hbranch : δ ≤ c*a := by
    have : 1/2 < a₀ := by nlinarith
    nlinarith
  have hbnd := (sharp_envelope s c p a δ v w u r B hs hc ha hp hd hv hc2 hu hr hb).1 hbranch
  have hlt' : 8*c*p*δ < 8*c₀*p*δ₀ := by
    have hcp : 0 < c := by linarith
    calc
      _ < 8*c*p*δ₀ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ ≤ _ := by gcongr
  exact (lt_irrefl _ ((hmodel.symm.le.trans hbnd).trans_lt hlt'))

end FirstLimit
