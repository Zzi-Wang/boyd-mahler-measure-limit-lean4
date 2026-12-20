module

public import Boyd.Specialization.UnivariateQuotients
public import Boyd.LowerBound.Multivariate

@[expose] public section

/-!
# From bounded relations to the lower bound for accumulation points
-/

open Filter Polynomial Set Topology
open scoped Polynomial

noncomputable section
namespace FirstLimit

open Manuscript.D23 Manuscript.D26 Sparse

/-- The univariate instance of Draft 26's second specialization fact, stated
as the hypothesis required by the reduction to Draft 27. -/
def TorsionSpecialization : Prop :=
  ∀ {R : ℕ} {e : ℕ → Positions R → ℕ}, stable e →
    ∀ {U V : AlgebraZ e}, U ≠ 0 → V ≠ 0 → IsRelPrime U V →
      ∀ᶠ k in atTop, ∀ Q : ℤ[X], Q.coeff 0 ≠ 0 →
        toLaurent Q ∣ Φ e k U → toLaurent Q ∣ Φ e k V →
        ∀ z : ℂ, aeval z Q = 0 → IsOfFinOrder z

private def relationCoord {R : ℕ} {e : ℕ → Positions R → ℕ} (he : stable e) :
    Lattice e ≃+ Index (Module.finrank ℤ (Lattice e)) := by
  let _ := free_lattice he
  exact (Module.finBasis ℤ (Lattice e)).equivFun.toAddEquiv.trans
    ⟨⟨toLex, ofLex, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

def evaluateLaurent (z : ℂˣ) : LaurentPolynomial ℤ →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z

/-- The finite-relation assertion from Bombieri–Masser–Zannier used in
Draft 26. It is stated for monomial substitutions without torsion translates. -/
def FiniteRelationBound : Prop :=
  ∀ (s : ℕ) (U V : Manuscript.D23.Laurent (Index s)), U ≠ 0 → V ≠ 0 → IsRelPrime U V →
    ∃ B : Finset (Index s), (∀ v ∈ B, v ≠ 0) ∧
      ∀ (ψ : Index s →+ ℤ) (z : ℂˣ), ¬ IsOfFinOrder (z : ℂ) →
        evaluateLaurent z (AddMonoidAlgebra.mapDomain ψ U) = 0 →
        evaluateLaurent z (AddMonoidAlgebra.mapDomain ψ V) = 0 →
        ∃ v ∈ B, ψ v = 0

/-- A finite list of exceptional monomial relations is avoided eventually on
the diagonal subsequence. A normalized common divisor therefore has torsion roots. -/
theorem torsion_specialization_of_finite_relations (hbound : FiniteRelationBound) :
    TorsionSpecialization := by
  intro R e he U V hU hV hUV
  let coord := relationCoord he
  let f := AddMonoidAlgebra.domCongr ℤ ℤ coord
  have hcop : IsRelPrime (f U) (f V) := by
    intro d hd hd'
    have hu := hUV (by simpa using map_dvd f.symm hd) (by simpa using map_dvd f.symm hd')
    simpa using hu.map f
  obtain ⟨B, hB, hroots⟩ := hbound _ (f U) (f V)
    ((map_ne_zero_iff _ f.injective).mpr hU) ((map_ne_zero_iff _ f.injective).mpr hV) hcop
  let ψ (k : ℕ) := (spec e k).toAddMonoidHom.comp coord.symm.toAddMonoidHom
  have havoid : ∀ᶠ k in atTop, ∀ v ∈ B, ψ k v ≠ 0 := by
    change ∀ᶠ k in atTop, ∀ v ∈ (B : Set _), ψ k v ≠ 0
    rw [eventually_all_finite B.finite_toSet]
    intro v hv
    exact avoids he (coord.symm v) (by simpa using hB v hv)
  have hmap (k : ℕ) (Q : AlgebraZ e) : AddMonoidAlgebra.mapDomain (ψ k) (f Q) = Φ e k Q := by
    change ((AddMonoidAlgebra.mapDomainRingHom ℤ (ψ k)).comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ coord.toAddMonoidHom)) Q = Φ e k Q
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
    congr 2
    ext v
    simp [ψ]
  filter_upwards [havoid] with k hk
  intro Q hQ0 hdU hdV z hz
  by_contra hnot
  have hzne : z ≠ 0 := by
    intro hzero
    rw [hzero, ← Polynomial.coeff_zero_eq_aeval_zero', algebraMap_int_eq] at hz
    exact hQ0 ((Int.castRingHom ℂ).injective_int (hz.trans (map_zero _).symm))
  let ζ : ℂˣ := Units.mk0 z hzne
  have hQeval : evaluateLaurent ζ (toLaurent Q) = 0 := by
    rw [evaluateLaurent, LaurentPolynomial.eval₂_toLaurent]
    simpa only [aeval_def, algebraMap_int_eq, ζ, Units.val_mk0] using hz
  have ev {W : LaurentPolynomial ℤ} (hd : toLaurent Q ∣ W) : evaluateLaurent ζ W = 0 := by
    obtain ⟨Y, rfl⟩ := hd
    rw [map_mul, hQeval, zero_mul]
  obtain ⟨v, hv, hψv⟩ := hroots (ψ k) ζ hnot
    (by rw [hmap]; exact ev hdU) (by rw [hmap]; exact ev hdV)
  exact hk v hv hψv

private theorem distinct_measures_of_accPt {x : ℝ} (hx : x ∈ derivedSet spectrum) :
    ∃ P : ℕ → ℤ[X], (∀ k, eligible (P k)) ∧ Function.Injective (fun k => M (P k)) ∧
      Tendsto (fun k => M (P k)) atTop (𝓝 x) := by
  rw [mem_derivedSet, accPt_iff_nhds] at hx
  let S := {P : ℤ[X] // eligible P ∧ 0 < dist (M P) x}
  have close (r : ℝ) (hr : 0 < r) : ∃ P : S, dist (M P.val) x < r := by
    obtain ⟨_, ⟨hy, ⟨P, hp, rfl⟩⟩, hne⟩ := hx _ (Metric.ball_mem_nhds x hr)
    exact ⟨⟨P, hp, dist_pos.mpr hne⟩, Metric.mem_ball.mp hy⟩
  let step (n : ℕ) (P : S) : S :=
    (close (min (dist (M P.val) x) (1 / ((n : ℝ) + 2))) (lt_min P.property.2 (by positivity))).choose
  have hstep (n : ℕ) (P : S) :
      dist (M (step n P).val) x < min (dist (M P.val) x) (1 / ((n : ℝ) + 2)) :=
    (close _ (lt_min P.property.2 (by positivity))).choose_spec
  let seq : ℕ → S := Nat.rec (close 1 one_pos).choose step
  have hdec : StrictAnti (fun n => dist (M (seq n).val) x) :=
    strictAnti_nat_of_succ_lt (fun n => (hstep n (seq n)).trans_le (min_le_left _ _))
  refine ⟨fun k => (seq k).val, fun k => (seq k).property.1,
    fun a b hab => hdec.injective (congrArg (dist · x) hab), ?_⟩
  have hbound (n : ℕ) : dist (M (seq n).val) x < 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => simpa [seq] using (close 1 one_pos).choose_spec
    | succ n =>
      convert (hstep n (seq n)).trans_le (min_le_right _ _) using 1
      push_cast
      ring
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)
  exact ht.mono fun n hn => (hbound n).trans hn

private theorem polyLength_nonneg (F : ℤ[X]) : 0 ≤ polyLength F :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The irreducible lower bound in Draft 27 follows from the stated
univariate torsion specialization property. -/
theorem lower_bound_of_torsion_specialization (htorsion : TorsionSpecialization)
    {x : ℝ} (hx : x ∈ derivedSet spectrum) : rho ≤ x := by
  obtain ⟨P, hP, hdistinct, hlim⟩ := distinct_measures_of_accPt hx
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show x < x + 1 by linarith)))
  let Q (k : ℕ) := P (k₀ + k)
  have hQ (k : ℕ) : eligible (Q k) := hP _
  have hQinj : Function.Injective (fun k => M (Q k)) :=
    hdistinct.comp (fun _ _ h => Nat.add_left_cancel h)
  have hQlim : Tendsto (fun k => M (Q k)) atTop (𝓝 x) :=
    hlim.comp ((strictMono_id.const_add k₀).tendsto_atTop)
  have hQbound (k : ℕ) : Real.log (M (Q k)) ≤ Real.log (x + 1) := by
    have hp : 0 < M (Q k) := zero_lt_one.trans_le
      (Polynomial.one_le_mahlerMeasure_of_ne_zero (hQ k).1.ne_zero)
    exact Real.log_le_log hp (le_of_lt (hk₀ (k₀ + k) (by omega)))
  obtain ⟨N, hN⟩ := ordinary_sparse_quotient (Real.log (x + 1))
  choose A B hA hB hr hAB using fun k => hN (Q k) (hQ k) (hQbound k)
  have hAlen (k : ℕ) : polyLength (A k) ≤ N :=
    (le_add_of_nonneg_right (polyLength_nonneg (B k))).trans (hAB k)
  have hBlen (k : ℕ) : polyLength (B k) ≤ N :=
    (le_add_of_nonneg_left (polyLength_nonneg (A k))).trans (hAB k)
  obtain ⟨φ, c, e, hφ, he, hout⟩ := bounded_words_subsequence N hAlen hBlen
  let S (n : ℕ) := Q (φ n)
  have hS (k : ℕ) : eligible (S k) := hQ _
  have hratio (k : ℕ) : S k * output e c false k = (S k).reverse * output e c true k := by
    rw [(hout k).1, (hout k).2]
    exact hr _
  have hA' k : output e c true k ≠ 0 := (hout k).1 ▸ hA (φ k)
  have hB' k : output e c false k ≠ 0 := (hout k).2 ▸ hB (φ k)
  obtain ⟨U, V, hU, hV, hUV, _, hUinv, hfactor⟩ :=
    specialize_reduced_forms he hS hA' hB' hratio
  have hlog := specialization_log_measure he hUV hfactor (htorsion he hU hV hUV)
  let coord := relationCoord he
  obtain ⟨hlimU, hdim⟩ := specialization_measure_limit he hU
    (fun k => (hS k).1.ne_zero) (hQinj.comp hφ.injective) hlog coord
  let f := AddMonoidAlgebra.domCongr ℤ ℤ coord
  have hU' : f U ≠ 0 := (map_ne_zero_iff _ f.injective).mpr hU
  have hinv : invert (f U) = f (invert U) := by
    change invert (AddMonoidAlgebra.mapDomainRingHom ℤ coord.toAddMonoidHom U) =
      AddMonoidAlgebra.mapDomainRingHom ℤ coord.toAddMonoidHom (invert U)
    exact invert_mapDomain coord.toAddMonoidHom U
  have hcop : IsRelPrime (f U) (invert (f U)) := by
    rw [hinv]
    intro d hd hd'
    have hu := hUinv (by simpa using map_dvd f.symm hd) (by simpa using map_dvd f.symm hd')
    simpa using hu.map f
  have hlimit : Tendsto (fun n => M (S n)) atTop (𝓝 x) := hQlim.comp hφ.tendsto_atTop
  have hxU := tendsto_nhds_unique hlimit hlimU
  have hrho : 0 < rho := Real.exp_pos _
  rw [hxU]
  calc
    rho = Real.exp (Real.log rho) := (Real.exp_log hrho).symm
    _ ≤ _ := Real.exp_le_exp.mpr (multivariate_lower_bound hU' hcop hdim)

end FirstLimit
