module

public import Boyd.Differential.FieldExtensions

@[expose] public section

/-!
# Trace and norm under differentiation
-/

noncomputable section

namespace Manuscript.D26

open Polynomial MvPolynomial PowerSeries Filter Finset BigOperators
open scoped Matrix IntermediateField

section JacobiTraceNorm

lemma deriv_prod {R E ι : Type*} [CommRing R] [CommRing E] [Algebra R E] [DecidableEq ι]
    (D : Derivation R E E) (s : Finset ι) (f : ι → E) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction with
  | empty => simp [D.map_one_eq_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm _ ((∏ i ∈ s, f i) * D (f a)), Finset.sum_insert ha]
    congr 1
    · rw [Finset.erase_insert ha]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have hna : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert hna, mul_assoc]

/-- Jacobi's formula `D (det M) = trace (adjugate M * M.map D)`. -/
theorem det_deriv {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    {d : ℕ} (D : Derivation R E E) (M : Matrix (Fin d) (Fin d) E) :
    D M.det = Matrix.trace (M.adjugate * M.map D) := by
  rw [Matrix.det_apply', map_sum]
  have hstep : ∀ σ : Equiv.Perm (Fin d),
      D (((Equiv.Perm.sign σ : ℤ) : E) * ∏ i : Fin d, M (σ i) i) =
        ∑ i : Fin d, ((Equiv.Perm.sign σ : ℤ) : E) *
          ((∏ j ∈ Finset.univ.erase i, M (σ j) j) * D (M (σ i) i)) := by
    intro σ
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul,
      deriv_prod D Finset.univ (fun i => M (σ i) i), Finset.mul_sum]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hcol : ∀ i : Fin d,
      (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : E) *
        ((∏ j ∈ Finset.univ.erase i, M (σ j) j) * D (M (σ i) i))) =
      ∑ r : Fin d, M.adjugate i r * D (M r i) := by
    intro i
    let v : Fin d → E := fun r => D (M r i)
    have hdet : (M.updateCol i v).det =
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : E) *
          ((∏ j ∈ Finset.univ.erase i, M (σ j) j) * D (M (σ i) i)) := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (M.updateCol i v) (σ j) j) (Finset.mem_univ i)]
      rw [Matrix.updateCol_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
    rw [← hdet, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [hcol]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply]

lemma lmulMatrix_deriv {R K : Type*} [Field R] [Field K] [Algebra R K]
    (E : IntermediateField R K) [FiniteDimensional E K]
    (δ : Derivation R K K) (δ_E : Derivation R E E)
    (hδ : ∀ e : E, (δ_E e : K) = δ (e : K)) (x : K) :
    let d := Module.finrank E K
    let b : Module.Basis (Fin d) E K := Module.finBasis E K
    let M : K → Matrix (Fin d) (Fin d) E := fun z =>
      LinearMap.toMatrix b b (Algebra.lmul E K z)
    let A : Matrix (Fin d) (Fin d) E := Matrix.of fun i j => b.repr (δ (b j)) i
    M (δ x) = (M x).map δ_E + A * M x - M x * A := by
  intro d b M A
  apply Matrix.ext
  intro r j
  have hx_eq : x * b j = ∑ i : Fin d, ((M x i j : E) : K) * b i := by
    change Algebra.lmul E K x (b j) = _
    conv_lhs => rw [← b.sum_repr (Algebra.lmul E K x (b j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [M, LinearMap.toMatrix_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
  have hL := congrArg δ hx_eq
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (b j)] at hL
  have hL1 : δ (∑ i : Fin d, ((M x i j : E) : K) * b i) =
      ∑ i : Fin d, ((δ_E (M x i j) : E) : K) * b i +
        ∑ i : Fin d, ((M x i j : E) : K) * δ (b i) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have hxb_δ : x * δ (b j) = ∑ l : Fin d, A l j • (x * b l) := by
    have hbj : δ (b j) = ∑ l : Fin d, ((A l j : E) : K) * b l := by
      conv_lhs => rw [← b.sum_repr (δ (b j))]
      rfl
    rw [hbj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change x * (A l j • b l) = A l j • (x * b l)
    rw [Algebra.smul_def, Algebra.smul_def]
    ring
  have hcoeff_L := congrArg (fun z : K => b.repr z r) (hL.trans hL1)
  have hrepr_lhs : b.repr (δ x * b j + x * δ (b j)) r = M (δ x) r j + (M x * A) r j := by
    rw [map_add, hxb_δ, map_sum, _root_.add_apply, _root_.sum_apply]
    congr 1
    · simp only [M, LinearMap.toMatrix_apply]
      rfl
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul, mul_comm (A l j)]
    simp only [M, LinearMap.toMatrix_apply]
    rfl
  have hrepr_rhs : b.repr (∑ i : Fin d, ((δ_E (M x i j) : E) : K) * b i +
      ∑ i : Fin d, ((M x i j : E) : K) * δ (b i)) r =
      (M x).map δ_E r j + (A * M x) r j := by
    rw [map_add, map_sum, map_sum, _root_.add_apply, _root_.sum_apply, _root_.sum_apply]
    congr 1
    · have hsum : (∑ i : Fin d, b.repr (((δ_E (M x i j) : E) : K) * b i) r) =
          ∑ i : Fin d, δ_E (M x i j) * if r = i then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change b.repr (δ_E (M x i j) • b i) r = _
        rw [map_smul, _root_.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
      rw [hsum]
      simp [mul_ite, Matrix.map_apply]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change b.repr (M x i j • δ (b i)) r = _
      rw [map_smul, _root_.smul_apply, smul_eq_mul, mul_comm]
      rfl
  rw [hrepr_lhs, hrepr_rhs] at hcoeff_L
  simp only [Matrix.sub_apply, Matrix.add_apply]
  exact eq_sub_of_add_eq hcoeff_L

/-- `Algebra.trace E K` commutes with a derivation `δ` preserving `E`. -/
theorem trace_deriv {R K : Type*} [Field R] [Field K] [Algebra R K]
    (E : IntermediateField R K) [FiniteDimensional E K]
    (δ : Derivation R K K) (δ_E : Derivation R E E)
    (hδ : ∀ e : E, (δ_E e : K) = δ (e : K)) (x : K) :
    Algebra.trace E K (δ x) = δ_E (Algebra.trace E K x) := by
  let d := Module.finrank E K
  let b := Module.finBasis E K
  let M : K → Matrix (Fin d) (Fin d) E := fun z => LinearMap.toMatrix b b (Algebra.lmul E K z)
  let A : Matrix (Fin d) (Fin d) E := Matrix.of fun i j => b.repr (δ (b j)) i
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  change Matrix.trace (M (δ x)) = δ_E (Matrix.trace (M x))
  have hM : M (δ x) = (M x).map δ_E + A * M x - M x * A := lmulMatrix_deriv E δ δ_E hδ x
  rw [hM, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm A (M x), add_sub_cancel_right]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

/-- `Algebra.norm E` logarithmic derivative formula via matrix adjugate. -/
theorem norm_deriv {R K : Type*} [Field R] [Field K] [Algebra R K]
    (E : IntermediateField R K) [FiniteDimensional E K]
    (δ : Derivation R K K) (δ_E : Derivation R E E)
    (hδ : ∀ e : E, (δ_E e : K) = δ (e : K)) (u : Kˣ) :
    Algebra.trace E K ((u⁻¹ : K) * δ (u : K)) * Algebra.norm E (u : K) =
      δ_E (Algebra.norm E (u : K)) := by
  let d := Module.finrank E K
  let b := Module.finBasis E K
  let M : K → Matrix (Fin d) (Fin d) E := fun z => LinearMap.toMatrix b b (Algebra.lmul E K z)
  let A : Matrix (Fin d) (Fin d) E := Matrix.of fun i j => b.repr (δ (b j)) i
  rw [Algebra.trace_eq_matrix_trace b, Algebra.norm_eq_matrix_det b]
  have hM_mul : ∀ a c : K, M (a * c) = M a * M c := fun a c => by
    dsimp only [M]
    rw [map_mul, LinearMap.toMatrix_mul]
  have hM_one : M 1 = 1 := by
    dsimp only [M]
    rw [map_one, LinearMap.toMatrix_one]
  have hM_inv : M (u⁻¹ : K) * M (u : K) = 1 := by
    rw [← hM_mul, inv_mul_cancel₀ u.ne_zero, hM_one]
  have hdet_eq : M (u : K) * M (u⁻¹ : K) = 1 := by
    rw [← hM_mul, mul_inv_cancel₀ u.ne_zero, hM_one]
  have hM_deriv : M (δ (u : K)) = (M (u : K)).map δ_E + A * M (u : K) - M (u : K) * A :=
    lmulMatrix_deriv E δ δ_E hδ (u : K)
  have hprod : M ((u⁻¹ : K) * δ (u : K)) =
      M (u⁻¹ : K) * (M (u : K)).map δ_E + M (u⁻¹ : K) * A * M (u : K) - A := by
    calc M ((u⁻¹ : K) * δ (u : K)) = M (u⁻¹ : K) * M (δ (u : K)) := hM_mul _ _
      _ = M (u⁻¹ : K) * ((M (u : K)).map δ_E + A * M (u : K) - M (u : K) * A) := by rw [hM_deriv]
      _ = M (u⁻¹ : K) * (M (u : K)).map δ_E + M (u⁻¹ : K) * (A * M (u : K)) -
            (M (u⁻¹ : K) * M (u : K)) * A := by simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
      _ = M (u⁻¹ : K) * (M (u : K)).map δ_E + M (u⁻¹ : K) * A * M (u : K) - A := by
        rw [hM_inv, Matrix.one_mul, Matrix.mul_assoc]
  have hcomm : Matrix.trace (M (u⁻¹ : K) * A * M (u : K) - A) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (M (u⁻¹ : K) * A) (M (u : K)),
      ← Matrix.mul_assoc, hdet_eq, Matrix.one_mul, sub_self]
  change Matrix.trace (M ((u⁻¹ : K) * δ (u : K))) * (M (u : K)).det = δ_E (M (u : K)).det
  have hsplit : Matrix.trace (M ((u⁻¹ : K) * δ (u : K))) =
      Matrix.trace (M (u⁻¹ : K) * (M (u : K)).map δ_E) := by
    rw [hprod]
    calc Matrix.trace (M (u⁻¹ : K) * (M (u : K)).map δ_E + M (u⁻¹ : K) * A * M (u : K) - A)
        = Matrix.trace (M (u⁻¹ : K) * (M (u : K)).map δ_E) +
            Matrix.trace (M (u⁻¹ : K) * A * M (u : K) - A) := by
          rw [add_sub_assoc, Matrix.trace_add]
      _ = Matrix.trace (M (u⁻¹ : K) * (M (u : K)).map δ_E) := by rw [hcomm, add_zero]
  rw [hsplit]
  have hadj_mul : (M (u : K)).det • M (u⁻¹ : K) = (M (u : K)).adjugate := by
    calc (M (u : K)).det • M (u⁻¹ : K)
        = ((M (u : K)).adjugate * M (u : K)) * M (u⁻¹ : K) := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (M (u : K)).adjugate * (M (u : K) * M (u⁻¹ : K)) := Matrix.mul_assoc _ _ _
      _ = (M (u : K)).adjugate := by rw [hdet_eq, Matrix.mul_one]
  calc Matrix.trace (M (u⁻¹ : K) * (M (u : K)).map δ_E) * (M (u : K)).det
      = (M (u : K)).det • Matrix.trace (M (u⁻¹ : K) * (M (u : K)).map δ_E) := by
        rw [smul_eq_mul, mul_comm]
    _ = Matrix.trace (((M (u : K)).det • M (u⁻¹ : K)) * (M (u : K)).map δ_E) := by
        rw [← Matrix.trace_smul, Matrix.smul_mul]
    _ = Matrix.trace ((M (u : K)).adjugate * (M (u : K)).map δ_E) := by rw [hadj_mul]
    _ = δ_E (M (u : K)).det := (det_deriv δ_E (M (u : K))).symm

end JacobiTraceNorm

end Manuscript.D26
