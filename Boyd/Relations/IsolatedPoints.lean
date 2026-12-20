module

public import Boyd.Relations.PlaneRestriction
public import Boyd.Relations.PlaneComponents
public import Boyd.Heights.DegreeBounds

@[expose] public section

open Finset Polynomial
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

open Manuscript.D23

/-- Take the coordinate of maximal exponent in the torus point. -/
theorem maxAbs_mul_weilHeight_le {K : Type*} [Field K] [NumberField K]
    {q : ℕ} (hq : 0 < q) (a : Index q) (ξ : K) {H : ℝ}
    (h : ∀ i : Fin q, weilHeight (ξ ^ ofLex a i) ≤ H) :
    (maxAbs a : ℝ) * weilHeight ξ ≤ H := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (⟨⟨0, hq⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin q)).Nonempty)
    (fun j : Fin q => (ofLex a j).natAbs)
  have he : maxAbs a = (ofLex a i).natAbs := hi
  have h' := h i
  rw [weilHeight_zpow] at h'
  rw [he]
  have habs : ((ofLex a i).natAbs : ℝ) = |(ofLex a i : ℝ)| := by
    calc
      _ = (((ofLex a i).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]
  simpa only [habs] using h'

private theorem heightDegree_exponent_lt {q : ℕ} (hq : 3 ≤ q) :
    (((q : ℝ) - 2) / ((q : ℝ) - 1)) * (1 + 1 / (q : ℝ)) < 1 := by
  have qR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  rw [show (1 + 1 / (q : ℝ)) = ((q : ℝ) + 1) / q by field_simp]
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hq1 hq0), one_mul]
  nlinarith

/-- The height-degree comparison at a common zero off the common components of
the two-dimensional section. The bound is independent of the exponents of
the specialization. -/
theorem isolated_section_exponent_bound {q : ℕ} (hq : 3 ≤ q)
    (P Q : Laurent (Index q)) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (ξ : K)
      (a e₁ e₂ : Index q) (α β : ℤ),
      ∀ (hξ : ξ ≠ 0), ¬ IsOfFinOrder ξ →
      IntermediateField.adjoin ℚ ({ξ} : Set K) = ⊤ →
      2 ≤ maxAbs a → a = α • e₁ + β • e₂ → IsCoprime α β →
      (maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) ≤
        5 * (q : ℝ) * (maxAbs a : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) →
      (∀ i : Fin q, weilHeight (ξ ^ ofLex a i) ≤ H) →
      evalMonomialSpecialization a (Units.mk0 ξ hξ) P = 0 →
      evalMonomialSpecialization a (Units.mk0 ξ hξ) Q = 0 →
      let f := planePolynomial P e₁ e₂
      let g := planePolynomial Q e₁ e₂
      (∀ d, d ∣ f → d ∣ g →
        (d.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ α) (ξ ^ β) ≠ 0) →
      (maxAbs a : ℝ) ≤ C := by
  let L : ℝ := 1 + 40 * (q : ℝ) * exponentLengthBound P * exponentLengthBound Q
  let θ : ℝ := ((q : ℝ) - 2) / ((q : ℝ) - 1)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨C, hC⟩ := bounded_exponent_of_height_degree (ε := 1 / (q : ℝ)) (β := θ)
    (one_div_pos.mpr hqR) (heightDegree_exponent_lt hq) hH hL
  refine ⟨C, ?_⟩
  intro K _ _ ξ a e₁ e₂ α β hξ htorsion hgen ha hrep hcop hplane hheight hP hQ f g hoff
  have hpos : 0 < (maxAbs a : ℝ) := by exact_mod_cast (show 0 < maxAbs a by omega)
  have hf : (f.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ α) (ξ ^ β) = 0 := by
    rw [hrep] at hP
    exact (planePolynomial_zero_iff P e₁ e₂ α β (Units.mk0 ξ hξ)).mpr hP
  have hg : (g.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ α) (ξ ^ β) = 0 := by
    rw [hrep] at hQ
    exact (planePolynomial_zero_iff Q e₁ e₂ α β (Units.mk0 ξ hξ)).mpr hQ
  have hf0 : f ≠ 0 := fun hz => hoff g (hz.symm ▸ dvd_zero g) dvd_rfl hg
  have hg0 : g ≠ 0 := fun hz => hoff f dvd_rfl (hz.symm ▸ dvd_zero f) hf
  obtain ⟨hfo, hfi⟩ := planePolynomial_bidegree P e₁ e₂
  obtain ⟨hgo, hgi⟩ := planePolynomial_bidegree Q e₁ e₂
  have hdeg := finrank_le_bivariate_bezout_off_common_components hξ hgen hcop
    hf0 hg0 hf hg hoff hfo hgo hfi hgi
  refine hC K ξ (maxAbs a) hξ htorsion hpos ?_
    (maxAbs_mul_weilHeight_le (by omega) a ξ hheight)
  have hcast : (Module.finrank ℚ K : ℝ) ≤
      (2 * planeShift Q e₂ : ℝ) * (2 * planeShift P e₁ : ℝ) +
        (2 * planeShift P e₂ : ℝ) * (2 * planeShift Q e₁ : ℝ) := by
    exact_mod_cast hdeg
  have hcoeff : 0 ≤ (8 : ℝ) * exponentLengthBound P * exponentLengthBound Q := by positivity
  have hnonneg : 0 ≤ (maxAbs a : ℝ) ^ θ := Real.rpow_nonneg hpos.le _
  calc
    _ ≤ _ := hcast
    _ = (8 * (exponentLengthBound P : ℝ) * exponentLengthBound Q) *
        ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) := by
      simp only [planeShift, Nat.cast_mul]
      ring
    _ ≤ (8 * (exponentLengthBound P : ℝ) * exponentLengthBound Q) *
        (5 * (q : ℝ) * (maxAbs a : ℝ) ^ θ) :=
      mul_le_mul_of_nonneg_left hplane hcoeff
    _ ≤ L * (maxAbs a : ℝ) ^ θ := by unfold L; nlinarith only [hnonneg]

/-- The two-dimensional section dichotomy for a primitive exponent vector.
Under a uniform height upper bound, an unbounded exponent must give a common
factor passing through the given point in the section. -/
theorem large_exponent_has_common_plane_factor {q : ℕ} (hq : 3 ≤ q)
    (P Q : Laurent (Index q)) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (ξ : K) (a : Index q),
      ∀ (hξ : ξ ≠ 0), ¬ IsOfFinOrder ξ →
      IntermediateField.adjoin ℚ ({ξ} : Set K) = ⊤ →
      (∀ d : ℤ, (∀ i : Fin q, d ∣ ofLex a i) → IsUnit d) →
      (∀ i : Fin q, weilHeight (ξ ^ ofLex a i) ≤ H) →
      evalMonomialSpecialization a (Units.mk0 ξ hξ) P = 0 →
      evalMonomialSpecialization a (Units.mk0 ξ hξ) Q = 0 →
      C < (maxAbs a : ℝ) →
      ∃ (e₁ e₂ : Index q) (α β : ℤ) (d : ℚ[X][X]),
        a = α • e₁ + β • e₂ ∧ IsCoprime α β ∧ 0 < gramDetZ e₁ e₂ ∧
        (maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) ≤
          5 * (q : ℝ) * (maxAbs a : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) ∧
        d ∣ planePolynomial P e₁ e₂ ∧ d ∣ planePolynomial Q e₁ e₂ ∧
        (d.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ α) (ξ ^ β) = 0 := by
  obtain ⟨C, hC⟩ := isolated_section_exponent_bound hq P Q hH
  refine ⟨max 2 C, fun K _ _ ξ a hξ hnt hgen hprim hheight hP hQ hlarge => ?_⟩
  have ha : 2 ≤ maxAbs a := by exact_mod_cast ((le_max_left 2 C).trans hlarge.le)
  obtain ⟨e₁, e₂, α, β, hrep, hcop, hgram, hsize⟩ := dirichlet_lagrange_gauss hq hprim ha
  have hex : ∃ d : ℚ[X][X], d ∣ planePolynomial P e₁ e₂ ∧ d ∣ planePolynomial Q e₁ e₂ ∧
      (d.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ α) (ξ ^ β) = 0 := by
    by_contra! h
    have hle := hC K ξ a e₁ e₂ α β hξ hnt hgen ha hrep hcop hsize hheight hP hQ h
    exact not_lt_of_ge hle ((le_max_right 2 C).trans_lt hlarge)
  obtain ⟨d, hdP, hdQ, hd⟩ := hex
  exact ⟨e₁, e₂, α, β, d, hrep, hcop, hgram, hsize, hdP, hdQ, hd⟩

end Manuscript.D26
