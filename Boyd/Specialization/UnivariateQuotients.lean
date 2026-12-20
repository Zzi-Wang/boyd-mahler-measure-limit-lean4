module

public import Boyd.Specialization.CoefficientLists
public import Boyd.LowerBound.NewtonGeometry

@[expose] public section

open UnitAddTorus Filter MeasureTheory Polynomial Topology
open scoped Polynomial Manuscript.D23

noncomputable section
namespace FirstLimit.Sparse

open Manuscript.D23 Manuscript.D26

private def indexOne : Index 1 ≃+ ℤ where
  toFun v := ofLex v 0
  invFun z := toLex fun _ => z
  left_inv v := by
    apply ofLex.injective
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem length_map_injective {G H : Type*} {f : G → H} (hf : Function.Injective f)
    (F : G →₀ ℤ) : length (F.mapDomain f) = length F := by
  classical
  rw [length, length, Finsupp.sum, Finsupp.sum, Finsupp.mapDomain_support_of_injective hf]
  rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
  simp_rw [Finsupp.mapDomain_apply_of_injective hf]

private theorem length_toLaurent (P : ℤ[X]) : length (toLaurent P).coeff = polyLength P := by
  rw [LaurentPolynomial.coeff_toLaurent, length_map_injective Nat.castEmbedding.injective]
  rfl

private theorem length_mul_T (F : LaurentPolynomial ℤ) (a : ℤ) :
    length (F * LaurentPolynomial.T a).coeff = length F.coeff := by
  have heq : (F * LaurentPolynomial.T a).coeff = F.coeff.mapDomain (· + a) := by
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add U V hU hV => rw [add_mul, AddMonoidAlgebra.coeff_add, hU, hV,
        AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
    | single k c =>
      change (AddMonoidAlgebra.single k c * AddMonoidAlgebra.single a 1).coeff = _
      rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single,
        Finsupp.mapDomain_single]
  rw [heq, length_map_injective (fun x y h => add_right_cancel h)]

private theorem length_domCongr {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (F : AddMonoidAlgebra ℤ G) :
    length (AddMonoidAlgebra.domCongr ℤ ℤ e F).coeff = length F.coeff := by
  classical
  simp only [length, Finsupp.sum, AddMonoidAlgebra.domCongr_support]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  rw [AddMonoidAlgebra.coeff_domCongr]
  change |(F.coeff (e.symm (e x)) : ℝ)| = |(F.coeff x : ℝ)|
  rw [e.symm_apply_apply]

theorem invert_mapDomain {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (F : AddMonoidAlgebra ℤ G) :
    invert (AddMonoidAlgebra.mapDomainRingHom ℤ f F) =
      AddMonoidAlgebra.mapDomainRingHom ℤ f (invert F) := by
  have hf : (-AddMonoidHom.id H).comp f = f.comp (-AddMonoidHom.id G) := by
    ext x
    simp
  unfold invert
  exact DFunLike.congr_fun
    ((AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) (-AddMonoidHom.id H) f).symm.trans
      ((congrArg (AddMonoidAlgebra.mapDomainRingHom ℤ) hf).trans
        (AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) f (-AddMonoidHom.id G)))) F

set_option maxHeartbeats 650000 in
/-- Draft 26, the sparse quotient in polynomial coordinates. The signed
reciprocal normalization and a common shift preserve the coefficient bound. -/
theorem ordinary_sparse_quotient (H : ℝ) :
    ∃ N : ℕ, ∀ P : ℤ[X], eligible P → Real.log (M P) ≤ H →
      ∃ A B : ℤ[X], A ≠ 0 ∧ B ≠ 0 ∧ P * B = P.reverse * A ∧
        polyLength A + polyLength B ≤ N := by
  obtain ⟨K, hK⟩ := Manuscript.D23.sparse H
  refine ⟨⌈K⌉₊, fun P hP hPM => ?_⟩
  let E := AddMonoidAlgebra.domCongr ℤ ℤ indexOne.symm
  let F : Manuscript.D23.Laurent (Index 1) := E (toLaurent P)
  have hF : F ≠ 0 := (map_ne_zero_iff _ E.injective).mpr
    (Polynomial.toLaurent_ne_zero.mpr hP.1.ne_zero)
  have hinv : invert F ≠ 0 := fun hz => hF (by rw [← invert_twice F, hz, map_zero])
  have hmatch : ∀ᶠ _k : ℕ in atTop,
      AddMonoidAlgebra.mapDomain indexOne.toAddMonoidHom F =
        toLaurent P * LaurentPolynomial.T 0 := by
    apply Eventually.of_forall
    intro _
    rw [LaurentPolynomial.T_zero, mul_one]
    exact E.symm_apply_apply _
  have hav (v : Index 1) (hv : v ≠ 0) :
      ∀ᶠ _k : ℕ in atTop, indexOne.toAddMonoidHom v ≠ 0 :=
    Eventually.of_forall fun _ h => hv (indexOne.injective (h.trans indexOne.map_zero.symm))
  have hconv := boyd_lawton_poly (P := F) (Q := fun _ => P) (n := fun _ => 0) hF hav hmatch
  have hlog : logMeasure F = Real.log (M P) := by
    have heq := tendsto_nhds_unique hconv tendsto_const_nhds
    rw [← heq, Real.log_exp]
  have hh : height F (invert F) = logMeasure F := by
    unfold height logMeasure
    congr 1
    funext t
    rw [joint, FirstLimit.torusEval_invert_norm, max_self]
  obtain ⟨U, V, hU, hV, hratio, hbound⟩ := hK 1 F (invert F) hF hinv (by rwa [hh, hlog])
  let A₀ : LaurentPolynomial ℤ := E.symm U
  let B₀ : LaurentPolynomial ℤ := E.symm V * LaurentPolynomial.T P.natDegree
  have hA₀ : A₀ ≠ 0 := (map_ne_zero_iff _ E.symm.injective).mpr hU
  have hB₀ : B₀ ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ E.symm.injective).mpr hV)
    (LaurentPolynomial.isUnit_T _).ne_zero
  have hquot : toLaurent P * B₀ = toLaurent P.reverse * A₀ := by
    have heq := congrArg E.symm hratio
    have hrec : E.symm (invert F) = invert (toLaurent P) := by
      change AddMonoidAlgebra.mapDomainRingHom ℤ indexOne.toAddMonoidHom (invert F) = _
      rw [← invert_mapDomain, show
        AddMonoidAlgebra.mapDomainRingHom ℤ indexOne.toAddMonoidHom F = toLaurent P from
          E.symm_apply_apply _]
    rw [map_mul, map_mul, hrec] at heq
    rw [show E.symm F = toLaurent P from E.symm_apply_apply _] at heq
    change toLaurent P * E.symm V = invert (toLaurent P) * A₀ at heq
    change toLaurent P * (E.symm V * LaurentPolynomial.T P.natDegree) =
      toLaurent P.reverse * A₀
    rw [reverse_laurent, ← mul_assoc, heq]
    ac_rfl
  obtain ⟨a, A, hA⟩ := A₀.exists_T_pow
  obtain ⟨b, B, hB⟩ := B₀.exists_T_pow
  let A' := A * X ^ b
  let B' := B * X ^ a
  have hA' : toLaurent A' = A₀ * LaurentPolynomial.T ((a : ℤ) + b) := by
    rw [show A' = A * X ^ b from rfl, map_mul, toLaurent_X_pow, hA, LaurentPolynomial.mul_T_assoc]
  have hB' : toLaurent B' = B₀ * LaurentPolynomial.T ((a : ℤ) + b) := by
    rw [show B' = B * X ^ a from rfl, map_mul, toLaurent_X_pow, hB, LaurentPolynomial.mul_T_assoc,
      add_comm (b : ℤ) a]
  refine ⟨A', B', ?_, ?_, ?_, ?_⟩
  · exact fun h => (mul_ne_zero hA₀ (LaurentPolynomial.isUnit_T _).ne_zero)
      (by rw [← hA', h, map_zero])
  · exact fun h => (mul_ne_zero hB₀ (LaurentPolynomial.isUnit_T _).ne_zero)
      (by rw [← hB', h, map_zero])
  · apply Polynomial.toLaurent_injective
    rw [show toLaurent (P * B') = toLaurent P * toLaurent B' from map_mul _ _ _,
      show toLaurent (P.reverse * A') = toLaurent P.reverse * toLaurent A' from map_mul _ _ _,
      hA', hB', ← mul_assoc, hquot, mul_assoc]
  · have hlenA : polyLength A' = length U.coeff := by
      rw [← length_toLaurent A', hA', length_mul_T]
      exact length_domCongr indexOne U
    have hlenB : polyLength B' = length V.coeff := by
      have hb₀ : B₀ = E.symm V * LaurentPolynomial.T P.natDegree := rfl
      rw [← length_toLaurent B', hB', length_mul_T]
      rw [hb₀, length_mul_T]
      exact length_domCongr indexOne V
    rw [hlenA, hlenB]
    exact hbound.trans (Nat.le_ceil K)

end FirstLimit.Sparse
