module

public import Boyd.Specialization.Irreducibility
public import Boyd.Specialization.TorsionRoots
public import Boyd.Specialization.LowRank

@[expose] public section

open UnitAddTorus Filter MeasureTheory Polynomial Topology
open scoped Polynomial Manuscript.D23

noncomputable section
namespace FirstLimit.Sparse

variable {R : ℕ} {e : ℕ → Positions R → ℕ}

/-- Draft 26, proof of the finite-list lemma. After quotienting the relation lattice
and reducing the two fixed forms, their specializations contain the original
polynomial and its reverse with the same common Laurent factor. -/
theorem specialize_reduced_forms (hs : stable e) {c : Positions R → ℤ} {P : ℕ → ℤ[X]}
    (hp : ∀ k, eligible (P k))
    (ha : ∀ k, output e c true k ≠ 0)
    (hb : ∀ k, output e c false k ≠ 0)
    (he : ∀ k, P k * output e c false k = (P k).reverse * output e c true k) :
    ∃ U V : AlgebraZ e, U ≠ 0 ∧ V ≠ 0 ∧ IsRelPrime U V ∧
      Associated U (invert V) ∧ IsRelPrime U (invert U) ∧
      ∀ᶠ k in atTop, ∃ C : LaurentPolynomial ℤ, C ≠ 0 ∧
        Φ e k U = toLaurent (P k) * C ∧ Φ e k V = toLaurent (P k).reverse * C := by
  let _ : UniqueFactorizationMonoid (LaurentPolynomial ℤ) :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℤ[X])) _
  have hne (b : Bool) (hout : ∀ k, output e c b k ≠ 0) : multivar e c b ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := (specializes e c).exists
    exact hout k (Polynomial.toLaurent_eq_zero.mp (by simpa [hz] using (hk b).symm))
  obtain ⟨U, V, D, hU, hV, hD, hUV, hDU, hDV, hassoc, hUinv⟩ :=
    cancel_pair hs (hne true ha) (hne false hb) (balanced_limit hs hp he)
  refine ⟨U, V, hU, hV, hUV, hassoc, hUinv, ?_⟩
  filter_upwards [specializes e c, separates_nonzero hs D hD] with k hspec hDk
  have hratio := congrArg toLaurent (he k)
  rw [map_mul, map_mul, ← hspec false, ← hspec true, ← hDV, ← hDU, map_mul, map_mul] at hratio
  have hred : toLaurent (P k) * Φ e k V = toLaurent (P k).reverse * Φ e k U := by
    rw [mul_left_comm, mul_left_comm (toLaurent (P k).reverse)] at hratio
    exact mul_left_cancel₀ hDk hratio
  have hdvd : toLaurent (P k) ∣ Φ e k U :=
    (eligible_toLaurent_relPrime_reverse (hp k)).dvd_of_dvd_mul_left
      (by rw [← hred]; exact dvd_mul_right _ _)
  obtain ⟨C, hC⟩ := hdvd
  have hPk : toLaurent (P k) ≠ 0 := Polynomial.toLaurent_ne_zero.mpr (hp k).1.ne_zero
  have hVeq : Φ e k V = toLaurent (P k).reverse * C := by
    rw [hC, mul_left_comm] at hred
    exact mul_left_cancel₀ hPk hred
  have hCne : C ≠ 0 := by
    intro h0
    apply ha k
    apply Polynomial.toLaurent_eq_zero.mp
    rw [← hspec true, ← hDU, map_mul, hC, h0, mul_zero, mul_zero]
  exact ⟨C, hCne, hC, hVeq⟩

private theorem const_dvd_iff_coeff {G : Type*} [AddCommGroup G]
    (r : ℤ) (F : AddMonoidAlgebra ℤ G) :
    AddMonoidAlgebra.single 0 r ∣ F ↔ ∀ v, r ∣ F.coeff v := by
  constructor
  · rintro ⟨Q, rfl⟩ v
    rw [AddMonoidAlgebra.coeff_single_zero_mul]
    exact dvd_mul_right _ _
  · intro h
    let Q : AddMonoidAlgebra ℤ G := .ofCoeff (F.coeff.mapRange (· / r) (Int.zero_ediv r))
    refine ⟨Q, ?_⟩
    ext v
    rw [AddMonoidAlgebra.coeff_single_zero_mul]
    exact (Int.mul_ediv_cancel_of_dvd (h v)).symm

private theorem const_dvd_of_specialized_const_dvd {k : ℕ} {F : AlgebraZ e}
    (hinj : Set.InjOn (spec e k) (F.coeff.support : Set (Lattice e))) {a : ℤ}
    (hd : LaurentPolynomial.C a ∣ Φ e k F) :
    AddMonoidAlgebra.single 0 a ∣ F := by
  have hd' : AddMonoidAlgebra.single 0 a ∣ Φ e k F := hd
  have hcoeff := (const_dvd_iff_coeff a _).mp hd'
  apply (const_dvd_iff_coeff a F).mpr
  intro v
  by_cases hv : v ∈ F.coeff.support
  · have hc := hcoeff (spec e k v)
    change a ∣ Finsupp.mapDomain (spec e k) F.coeff (spec e k v) at hc
    rw [Finsupp.mapDomain_apply' (F.coeff.support : Set (Lattice e)) _ (by rfl) hinj hv] at hc
    exact hc
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact dvd_zero _

/-- Draft 26, second specialization fact, content step. Once the two supports
are separately injective, any normalized common factor is primitive. -/
theorem primitive_common_factor (hs : stable e) {U V : AlgebraZ e}
    (hUV : IsRelPrime U V) :
    ∀ᶠ k in atTop, ∀ Q : ℤ[X], toLaurent Q ∣ Φ e k U → toLaurent Q ∣ Φ e k V →
      Q.IsPrimitive := by
  filter_upwards [sep_on hs U.coeff.support, sep_on hs V.coeff.support] with k hU hV
  intro Q hdU hdV
  apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro a ha
  have hmap : LaurentPolynomial.C a ∣ toLaurent Q := by
    rw [← Polynomial.toLaurent_C]
    exact map_dvd toLaurent ha
  have hu := const_dvd_of_specialized_const_dvd hU (hmap.trans hdU)
  have hv := const_dvd_of_specialized_const_dvd hV (hmap.trans hdV)
  obtain ⟨W, hW⟩ := isUnit_iff_exists_inv.mp (hUV hu hv)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨W.coeff 0, ?_⟩
  simpa only [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_one_zero]
    using congrArg (fun F : AlgebraZ e => F.coeff 0) hW

open Manuscript.D26 in
/-- Draft 26, removal of the primitive common factor of measure one. The
root condition is the input supplied by the unlikely-intersection step. -/
theorem specialization_log_measure (hs : stable e) {U V : AlgebraZ e}
    (hUV : IsRelPrime U V) {P : ℕ → ℤ[X]}
    (hfactor : ∀ᶠ k in atTop, ∃ C : LaurentPolynomial ℤ, C ≠ 0 ∧
      Φ e k U = toLaurent (P k) * C ∧ Φ e k V = toLaurent (P k).reverse * C)
    (htorsion : ∀ᶠ k in atTop, ∀ Q : ℤ[X], Q.coeff 0 ≠ 0 →
      toLaurent Q ∣ Φ e k U → toLaurent Q ∣ Φ e k V →
      ∀ z : ℂ, aeval z Q = 0 → IsOfFinOrder z) :
    ∀ᶠ k in atTop, (∫ t : UnitAddCircle, Real.log ‖eval1 (laurentToComplex (Φ e k U)) t‖) =
      Real.log (M (P k)) := by
  filter_upwards [hfactor, htorsion, primitive_common_factor hs hUV] with k hf ht hprim
  obtain ⟨C, hC, hu, hv⟩ := hf
  obtain ⟨Q, a, hQ0, hQa⟩ := normalize_laurent hC
  have hd : toLaurent Q ∣ C := by rw [hQa]; exact dvd_mul_right _ _
  have hdU := hd.trans (show C ∣ Φ e k U by rw [hu]; exact dvd_mul_left _ _)
  have hdV := hd.trans (show C ∣ Φ e k V by rw [hv]; exact dvd_mul_left _ _)
  have hMQ := M_eq_one_of_torsion_roots (hprim Q hdU hdV) hQ0 (ht Q hQ0 hdU hdV)
  have hpoly : Φ e k U = toLaurent (P k * Q) * LaurentPolynomial.T a := by
    rw [hu, hQa, map_mul, mul_assoc]
  rw [hpoly]
  simp_rw [eval1_mul_T_norm]
  rw [← log_M_eq_integral, M_mul, hMQ, mul_one]

open Manuscript.D23 Manuscript.D26 in
/-- Draft 26, the derived-set argument applied to a fixed Laurent pair. The
values converge to the measure of the numerator, which has Newton dimension
at least two if the univariate values are pairwise distinct. -/
theorem specialization_measure_limit (hs : stable e) {U : AlgebraZ e} (hU : U ≠ 0)
    {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0) (hdistinct : Function.Injective (fun k => M (P k)))
    (hlog : ∀ᶠ k in atTop,
      (∫ t : UnitAddCircle, Real.log ‖eval1 (laurentToComplex (Φ e k U)) t‖) =
        Real.log (M (P k)))
    {s : ℕ} (coord : Lattice e ≃+ Index s) :
    Tendsto (fun k => M (P k)) atTop
      (𝓝 (Real.exp (logMeasure (AddMonoidAlgebra.domCongr ℤ ℤ coord U)))) ∧
      2 ≤ newtonDim (AddMonoidAlgebra.domCongr ℤ ℤ coord U) := by
  let U' := AddMonoidAlgebra.domCongr ℤ ℤ coord U
  have hU' : U' ≠ 0 := by
    change AddMonoidAlgebra.domCongr ℤ ℤ coord U ≠ 0
    exact (map_ne_zero_iff _ (AddMonoidAlgebra.domCongr ℤ ℤ coord).injective).mpr hU
  let ψ (k : ℕ) : Manuscript.D23.Index s →+ ℤ :=
    (spec e k).toAddMonoidHom.comp coord.symm.toAddMonoidHom
  have hψ (v : Manuscript.D23.Index s) (hv : v ≠ 0) :
      ∀ᶠ k in atTop, ψ k v ≠ 0 := avoids hs _ (by simpa using hv)
  have hmap (k : ℕ) : AddMonoidAlgebra.mapDomain (ψ k) U' = Φ e k U := by
    change ((AddMonoidAlgebra.mapDomainRingHom ℤ (ψ k)).comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ coord.toAddMonoidHom)) U = Φ e k U
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
    congr 2
    ext v
    simp [ψ]
  have hlog' : ∀ᶠ k in atTop,
      (∫ t : UnitAddCircle, Real.log ‖eval1 (spec1 (ψ k) U') t‖) = Real.log (M (P k)) := by
    filter_upwards [hlog] with k hk
    rw [spec1, hmap, hk]
  have hMpos k : 0 < M (P k) :=
    zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero (hP k))
  refine ⟨?_, ?_⟩
  · have hlim := (boyd_lawton hU' hψ).congr' (by
      filter_upwards [hlog'] with k hk
      simpa only [eval1_spec1] using hk)
    exact (Real.continuous_exp.continuousAt.tendsto.comp hlim).congr
      (fun k => Real.exp_log (hMpos k))
  · by_contra hdim
    change ¬ 2 ≤ newtonDim U' at hdim
    obtain ⟨L, hL⟩ := small_rank_eventually_constant hU' (by omega) hψ
    have hc := (hL.and hlog').mono (fun k hk => hk.2.symm.trans hk.1)
    obtain ⟨n, hn⟩ := eventually_atTop.mp hc
    have heq : M (P n) = M (P (n + 1)) :=
      (Real.log_injOn_pos (hMpos n) (hMpos (n + 1))) ((hn n le_rfl).trans (hn _ (by omega)).symm)
    exact Nat.succ_ne_self n (hdistinct heq).symm

end FirstLimit.Sparse
