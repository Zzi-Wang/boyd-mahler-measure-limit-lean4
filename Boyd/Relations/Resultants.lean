module

public import Boyd.Specialization.UnimodularMaps
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Polynomial Finset Matrix BigOperators
open scoped Polynomial

noncomputable section

namespace Manuscript.D26

open Manuscript.D23

/-!
# Sylvester Resultant, Bihomogeneous Bézout Bound, and Dirichlet–Lagrange–Gauss 2D Reduction

Provides:
1. `sylvesterMatrix` and `polyResultant` over any commutative ring `R`, together with:
   - `polyResultant_mem_ideal`: `∃ A B : R[X], C (polyResultant f g m n) = A * f + B * g`.
   - `polyResultant_ne_zero`: nonzero for coprime polynomials over a UFD / field.
   - `polyResultant_natDegree_le`: bidegree bound for `f, g : K[X][X]`.
   - `common_roots_card_le`: bihomogeneous Bézout bound `S.card ≤ n * d₁ + m * d₂`
     for any finite set `S` of common roots of `f, g : K[X][X]` with `polyResultant f g m n ≠ 0`.
2. `dirichlet_lagrange_gauss`: for primitive `a : Index q` (`q ≥ 3`, `2 ≤ maxAbs a`),
   constructs `e₁, e₂ : Index q` and coprime `α, β : ℤ` with `a = α • e₁ + β • e₂`
   and `(maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) ≤ 5 * q * (maxAbs a) ^ ((q - 2) / (q - 1))`.
-/

/-- The `(n + m) × (n + m)` Sylvester matrix of `f, g : R[X]` with degree bounds `m, n`,
indexed with lowest powers first: rows `0 .. n-1` are shifts `X^i * f`, rows `n .. n+m-1` are `X^i * g`. -/
def sylvesterMatrix {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  Matrix.of fun r j =>
    if (r : ℕ) < n then
      if (r : ℕ) ≤ (j : ℕ) then f.coeff ((j : ℕ) - (r : ℕ)) else 0
    else
      let i := (r : ℕ) - n
      if i ≤ (j : ℕ) then g.coeff ((j : ℕ) - i) else 0

/-- The resultant `det (sylvesterMatrix f g m n)`. -/
def polyResultant {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) : R :=
  (sylvesterMatrix f g m n).det

lemma sylvesterMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : R[X]) (m n : ℕ) :
    (sylvesterMatrix f g m n).map φ = sylvesterMatrix (f.map φ) (g.map φ) m n := by
  ext r j
  simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply]
  split_ifs <;> simp

lemma polyResultant_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : R[X]) (m n : ℕ) :
    φ (polyResultant f g m n) = polyResultant (f.map φ) (g.map φ) m n := by
  rw [polyResultant, polyResultant, RingHom.map_det]
  congr 1
  exact sylvesterMatrix_map φ f g m n

private lemma coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

lemma sylvesterMatrix_row_poly {R : Type*} [CommRing R] {f g : R[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (r : Fin (n + m)) :
    (∑ j : Fin (n + m), C (sylvesterMatrix f g m n r j) * X ^ (j : ℕ)) =
      if (r : ℕ) < n then X ^ (r : ℕ) * f else X ^ ((r : ℕ) - n) * g := by
  apply AddMonoidAlgebra.ext; ext d
  change (∑ j : Fin (n + m), C (sylvesterMatrix f g m n r j) * X ^ (j : ℕ)).coeff d =
    (if (r : ℕ) < n then X ^ (r : ℕ) * f else X ^ ((r : ℕ) - n) * g).coeff d
  rw [coeff_finset_sum]
  have hterm : ∀ j : Fin (n + m), (C (sylvesterMatrix f g m n r j) * X ^ (j : ℕ)).coeff d =
      if (j : ℕ) = d then sylvesterMatrix f g m n r j else 0 := fun j => by
    rw [coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> first | rfl | omega
  simp_rw [hterm]
  split_ifs with hr
  · rw [coeff_X_pow_mul']
    by_cases hd : d < n + m
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp only [↓reduceIte, sylvesterMatrix, Matrix.of_apply, ite_eq_left hr]
      · intro j _ hne; exact ite_eq_right (fun h => hne (Fin.ext h))
      · intro h; exact (h (mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · split_ifs with hrd
        · symm; exact coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      · intro j _; exact ite_eq_right (by omega)
  · rw [coeff_X_pow_mul']
    by_cases hd : d < n + m
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp only [↓reduceIte, sylvesterMatrix, Matrix.of_apply, ite_eq_right hr]
      · intro j _ hne; exact ite_eq_right (fun h => hne (Fin.ext h))
      · intro h; exact (h (mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · split_ifs with hrd
        · symm; exact coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      · intro j _; exact ite_eq_right (by omega)

/-- `polyResultant f g m n` lies in the ideal `(f, g)` of `R[X]` whenever `0 < n + m`. -/
theorem polyResultant_mem_ideal {R : Type*} [CommRing R] {f g : R[X]} {m n : ℕ}
    (hpos : 0 < n + m) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    ∃ A B : R[X], C (polyResultant f g m n) = A * f + B * g := by
  let S := sylvesterMatrix f g m n
  let adj := S.adjugate
  let z0 : Fin (n + m) := ⟨0, hpos⟩
  let A : R[X] := ∑ r : Fin (n + m), if (r : ℕ) < n then C (adj z0 r) * X ^ (r : ℕ) else 0
  let B : R[X] := ∑ r : Fin (n + m), if (r : ℕ) < n then 0 else C (adj z0 r) * X ^ ((r : ℕ) - n)
  refine ⟨A, B, ?_⟩
  have hAB : A * f + B * g =
      ∑ r : Fin (n + m), C (adj z0 r) * (if (r : ℕ) < n then X ^ (r : ℕ) * f else X ^ ((r : ℕ) - n) * g) := by
    dsimp only [A, B]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  rw [hAB]
  have hstep : (∑ r : Fin (n + m), C (adj z0 r) *
      (if (r : ℕ) < n then X ^ (r : ℕ) * f else X ^ ((r : ℕ) - n) * g)) =
      ∑ j : Fin (n + m), C ((adj * S) z0 j) * X ^ (j : ℕ) := by
    simp_rw [← sylvesterMatrix_row_poly hf hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul]; ring
  rw [hstep]
  have hadj : adj * S = S.det • (1 : Matrix (Fin (n + m)) (Fin (n + m)) R) :=
    Matrix.adjugate_mul S
  rw [hadj]
  rw [Finset.sum_eq_single z0]
  · simp [z0, polyResultant, S]
  · intro j _ hne
    simp [Matrix.smul_apply, hne.symm]
  · intro h; exact (h (mem_univ _)).elim

/-- Over a field `K`, a nonzero vector in the left kernel of `sylvesterMatrix f g m n`
gives polynomials `A, B : K[X]` (not both zero) with `A.natDegree < n`, `B.natDegree < m`,
and `A * f + B * g = 0`. -/
lemma left_kernel_sylvester {K : Type*} [Field K] {f g : K[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (v : Fin (n + m) → K) :
    (∀ j : Fin (n + m), ∑ r : Fin (n + m), v r * sylvesterMatrix f g m n r j = 0) ↔
      (∑ r : Fin (n + m), if (r : ℕ) < n then C (v r) * X ^ (r : ℕ) else 0) * f +
      (∑ r : Fin (n + m), if (r : ℕ) < n then 0 else C (v r) * X ^ ((r : ℕ) - n)) * g = 0 := by
  have hlin : (∑ r : Fin (n + m), if (r : ℕ) < n then C (v r) * X ^ (r : ℕ) else 0) * f +
      (∑ r : Fin (n + m), if (r : ℕ) < n then 0 else C (v r) * X ^ ((r : ℕ) - n)) * g =
      ∑ j : Fin (n + m), C (∑ r : Fin (n + m), v r * sylvesterMatrix f g m n r j) * X ^ (j : ℕ) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    have h1 : ∀ r : Fin (n + m),
        (if (r : ℕ) < n then C (v r) * X ^ (r : ℕ) else 0) * f +
        (if (r : ℕ) < n then 0 else C (v r) * X ^ ((r : ℕ) - n)) * g =
        C (v r) * (if (r : ℕ) < n then X ^ (r : ℕ) * f else X ^ ((r : ℕ) - n) * g) := fun r => by
      split_ifs <;> ring
    simp_rw [h1, ← sylvesterMatrix_row_poly hf hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul]; ring
  rw [hlin]
  constructor
  · intro hv; simp [hv]
  · intro h0 j
    have hc := congrArg (fun P : K[X] => P.coeff (j : ℕ)) h0
    rw [coeff_finset_sum, coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl] at hc; exact hc
    · intro k _ hne
      rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm))]
    · intro h; exact (h (mem_univ _)).elim

/-- Over a field `K`, if `f, g : K[X]` are coprime with `f.natDegree = m` and `g.natDegree = n`
(and at least one of `m, n` is positive, or `f ≠ 0, g ≠ 0`), then `polyResultant f g m n ≠ 0`. -/
theorem polyResultant_ne_zero_of_field {K : Type*} [Field K] {f g : K[X]} {m n : ℕ}
    (_hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hcop : IsRelPrime f g) :
    polyResultant f g m n ≠ 0 := by
  intro hdet0
  have hdet' : (sylvesterMatrix f g m n)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet'
  have hker : ∀ j : Fin (n + m), ∑ r : Fin (n + m), v r * sylvesterMatrix f g m n r j = 0 := by
    intro j
    have h := congrFun hv_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h
    simpa [mul_comm] using h
  have heq := (left_kernel_sylvester hf.le hg.le v).mp hker
  set A : K[X] := ∑ r : Fin (n + m), if (r : ℕ) < n then C (v r) * X ^ (r : ℕ) else 0
  set B : K[X] := ∑ r : Fin (n + m), if (r : ℕ) < n then 0 else C (v r) * X ^ ((r : ℕ) - n)
  have hA_coeff : ∀ k : ℕ, A.coeff k = if h : k < n then v ⟨k, by omega⟩ else 0 := by
    intro k
    dsimp only [A]
    rw [coeff_finset_sum]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · simp [hk]
      · intro r _ hne
        split_ifs with hr
        · rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm))]
        · simp
      · intro h; exact (h (mem_univ _)).elim
    · apply Finset.sum_eq_zero; intro r _
      split_ifs with hr
      · rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · simp
  have hB_coeff : ∀ k : ℕ, B.coeff k = if h : k < m then v ⟨n + k, by omega⟩ else 0 := by
    intro k
    dsimp only [B]
    rw [coeff_finset_sum]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨n + k, by omega⟩]
      · simp [show ¬(n + k < n) by omega]
      · intro r _ hne
        split_ifs with hr
        · simp
        · rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext (by dsimp; omega)))]
      · intro h; exact (h (mem_univ _)).elim
    · apply Finset.sum_eq_zero; intro r _
      split_ifs with hr
      · simp
      · rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne; ext r
    by_cases hr : (r : ℕ) < n
    · have := congrArg (fun P : K[X] => P.coeff (r : ℕ)) hboth.1
      rw [hA_coeff, dite_eq_left hr, coeff_zero] at this
      exact this
    · have hlt : (r : ℕ) - n < m := by omega
      have := congrArg (fun P : K[X] => P.coeff ((r : ℕ) - n)) hboth.2
      rw [hB_coeff, dite_eq_left hlt, coeff_zero] at this
      have hidx : (⟨n + ((r : ℕ) - n), by omega⟩ : Fin (n + m)) = r := Fin.ext (by dsimp; omega)
      rwa [hidx] at this
  have hA_ne : A ≠ 0 := by
    rcases hAB_ne with hA | hB
    · exact hA
    · intro hA0; rw [hA0, zero_mul, zero_add] at heq
      exact (mul_eq_zero.mp heq).elim hB hg0
  have hA_deg : A.natDegree < n := by
    by_cases hn0 : n = 0
    · exfalso; apply hA_ne; apply AddMonoidAlgebra.ext; ext k
      change A.coeff k = (0 : K[X]).coeff k
      rw [hA_coeff, dite_eq_right (by omega), coeff_zero]
    · rw [Polynomial.natDegree_lt_iff_degree_lt hA_ne]
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk; rw [hA_coeff, dite_eq_right (by omega)]
  have hgdvd : g ∣ A := by
    have hmul : g ∣ A * f := ⟨-B, by linear_combination heq⟩
    exact hcop.symm.dvd_of_dvd_mul_right hmul
  have hle : g.natDegree ≤ A.natDegree := Polynomial.natDegree_le_of_dvd hgdvd hA_ne
  omega

/-- If `f, g : R[X]` are nonzero in a domain `R` and their images in `(FractionRing R)[X]` are coprime,
then `polyResultant f g f.natDegree g.natDegree ≠ 0`. -/
theorem polyResultant_ne_zero_of_isRelPrime_frac {R : Type*} [CommRing R] [IsDomain R]
    {f g : R[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hcop : IsRelPrime (f.map (algebraMap R (FractionRing R)))
                       (g.map (algebraMap R (FractionRing R)))) :
    polyResultant f g f.natDegree g.natDegree ≠ 0 := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  intro h0
  have hmap0 : polyResultant (f.map φ) (g.map φ) f.natDegree g.natDegree = 0 := by
    rw [← polyResultant_map φ, h0, map_zero]
  exact polyResultant_ne_zero_of_field ((Polynomial.map_ne_zero_iff hφ).mpr hf0)
    ((Polynomial.map_ne_zero_iff hφ).mpr hg0)
    (Polynomial.natDegree_map_eq_of_injective hφ f)
    (Polynomial.natDegree_map_eq_of_injective hφ g) hcop hmap0

/-- Degree bound for the resultant of bivariate polynomials `f, g : K[X][X]`. -/
theorem polyResultant_natDegree_le {K : Type*} [Field K] {f g : K[X][X]} {m n d₁ d₂ : ℕ}
    (hf : ∀ k, (f.coeff k).natDegree ≤ d₁) (hg : ∀ k, (g.coeff k).natDegree ≤ d₂) :
    (polyResultant f g m n).natDegree ≤ n * d₁ + m * d₂ := by
  rw [polyResultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (n + m), sylvesterMatrix f g m n (σ i) i).natDegree ≤
      (∏ i : Fin (n + m), sylvesterMatrix f g m n (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin (n + m), (sylvesterMatrix f g m n (σ i) i).natDegree
      ≤ ∑ i : Fin (n + m), if (σ i : ℕ) < n then d₁ else d₂ := by
        apply Finset.sum_le_sum
        intro i _
        simp only [sylvesterMatrix, Matrix.of_apply]
        split_ifs
        · exact hf _
        · simp
        · exact hg _
        · simp
    _ = ∑ r : Fin (n + m), if (r : ℕ) < n then d₁ else d₂ :=
        Equiv.sum_comp σ (fun r : Fin (n + m) => if (r : ℕ) < n then d₁ else d₂)
    _ = (Finset.univ.filter (fun r : Fin (n + m) => (r : ℕ) < n)).card * d₁ +
        (Finset.univ.filter (fun r : Fin (n + m) => ¬((r : ℕ) < n))).card * d₂ := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    _ = n * d₁ + m * d₂ := by
        have hc1 : (Finset.univ.filter (fun r : Fin (n + m) => (r : ℕ) < n)).card = n := by
          have heq : Finset.univ.filter (fun r : Fin (n + m) => (r : ℕ) < n) =
              Finset.univ.image (Fin.castAdd m) := by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_image]
            constructor
            · intro h; exact ⟨⟨r, h⟩, Fin.ext rfl⟩
            · rintro ⟨a, rfl⟩; exact a.isLt
          rw [heq, Finset.card_image_of_injective _ (Fin.castAdd_injective n m), Finset.card_fin]
        have hc2 : (Finset.univ.filter (fun r : Fin (n + m) => ¬((r : ℕ) < n))).card = m := by
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + m))))
            (p := fun r => (r : ℕ) < n)
          rw [Finset.card_fin, hc1] at hsum; omega
        rw [hc1, hc2]

/-- If `M : Matrix (Fin N) (Fin N) K[X]` evaluated at `s₀ : K` has `k` linearly independent vectors
in its left kernel, then `(X - C s₀)^k ∣ M.det`. -/
theorem pow_sub_C_dvd_det_of_left_kernel {K : Type*} [Field K] {N k : ℕ}
    (M : Matrix (Fin N) (Fin N) K[X]) (s₀ : K)
    (v : Fin k → (Fin N → K)) (hv_li : LinearIndependent K v)
    (hv_ker : ∀ i : Fin k, ∀ j : Fin N,
      ∑ r : Fin N, v i r * (M r j).eval s₀ = 0) :
    (X - C s₀) ^ k ∣ M.det := by
  have hkN : k ≤ N := by
    have h := hv_li.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h
    exact h
  let S : Set (Fin N → K) := Set.range v
  have hS_li : LinearIndepOn K id S := by
    let e : S ≃ Fin k := (Equiv.ofInjective v hv_li.injective).symm
    have hcomp : ((↑) : S → (Fin N → K)) = v ∘ e := by
      funext x
      exact (congrArg Subtype.val ((Equiv.ofInjective v hv_li.injective).apply_symm_apply x)).symm
    show LinearIndependent K (id ∘ ((↑) : S → (Fin N → K)))
    rw [Function.id_comp, hcomp]
    exact hv_li.comp e e.injective
  let bT := Module.Basis.extend hS_li
  let T := hS_li.extend (Set.subset_univ S)
  have hT_sub : S ⊆ T := Module.Basis.subset_extend hS_li
  have hT_fin : Finite T := Module.Finite.finite_basis bT
  let _ : Fintype T := Fintype.ofFinite T
  have hcardT : Fintype.card T = N := by
    have := Module.finrank_eq_card_basis bT
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  -- Partition `T` into `range v` (size `k`) and `T \ range v` (size `N - k`)
  classical
  let e1 : Fin k ≃ {t : T // t.1 ∈ Set.range v} :=
    Equiv.ofBijective (fun i => ⟨⟨v i, hT_sub ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩) ⟨
      fun i j h => hv_li.injective (congrArg (fun x => x.1.1) h),
      fun ⟨⟨x, hxT⟩, ⟨i, hi⟩⟩ => ⟨i, by apply Subtype.ext; apply Subtype.ext; exact hi⟩⟩
  have hcard_rest : Fintype.card {t : T // t.1 ∉ Set.range v} = N - k := by
    have hsum := Fintype.card_subtype_compl (fun t : T => t.1 ∈ Set.range v)
    rw [hcardT, ← Fintype.card_congr e1, Fintype.card_fin] at hsum
    omega
  let e2 : Fin (N - k) ≃ {t : T // t.1 ∉ Set.range v} :=
    (Fintype.equivFinOfCardEq hcard_rest).symm
  let w : Fin N → (Fin N → K) := fun r =>
    if h : (r : ℕ) < k then v ⟨r, h⟩ else (e2 ⟨(r : ℕ) - k, by omega⟩).1.1
  let eAll : Fin N ≃ T :=
    Equiv.ofBijective (fun r =>
      if h : (r : ℕ) < k then (e1 ⟨r, h⟩).1 else (e2 ⟨(r : ℕ) - k, by omega⟩).1)
      ⟨fun r₁ r₂ h => by
        by_cases h1 : (r₁ : ℕ) < k <;> by_cases h2 : (r₂ : ℕ) < k
        · simp only [dite_eq_left h1, dite_eq_left h2] at h
          have h12 := e1.injective (Subtype.ext h)
          exact Fin.ext (by simpa using congrArg Fin.val h12)
        · simp only [dite_eq_left h1, dite_eq_right h2] at h
          have hm1 := (e1 ⟨r₁, h1⟩).2
          have hm2 := (e2 ⟨(r₂ : ℕ) - k, by omega⟩).2
          rw [h] at hm1; exact (hm2 hm1).elim
        · simp only [dite_eq_right h1, dite_eq_left h2] at h
          have hm1 := (e2 ⟨(r₁ : ℕ) - k, by omega⟩).2
          have hm2 := (e1 ⟨r₂, h2⟩).2
          rw [h] at hm1; exact (hm1 hm2).elim
        · simp only [dite_eq_right h1, dite_eq_right h2] at h
          have := e2.injective (Subtype.ext h)
          have hval := congrArg Fin.val this
          dsimp at hval; exact Fin.ext (by omega),
       fun t => by
        by_cases ht : t.1 ∈ Set.range v
        · obtain ⟨i, hi⟩ := e1.surjective ⟨t, ht⟩
          refine ⟨⟨i, by omega⟩, ?_⟩
          simp only [dite_eq_left i.isLt]
          exact congrArg Subtype.val hi
        · obtain ⟨j, hj⟩ := e2.surjective ⟨t, ht⟩
          refine ⟨⟨k + j, by omega⟩, ?_⟩
          simp only [dite_eq_right (by omega : ¬(k + (j : ℕ) < k))]
          have hidx : (⟨k + (j : ℕ) - k, by omega⟩ : Fin (N - k)) = j := Fin.ext (by dsimp; omega)
          rw [hidx]; exact congrArg Subtype.val hj⟩
  let b : Module.Basis (Fin N) K (Fin N → K) := bT.reindex eAll.symm
  have hb_eq : ∀ r : Fin N, b r = w r := fun r => by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm, bT, Module.Basis.extend_apply_self,
      eAll, e1, Equiv.ofBijective_apply, w]
    split_ifs <;> rfl
  let P : Matrix (Fin N) (Fin N) K := Matrix.of fun r c => w r c
  have hP_det_ne : P.det ≠ 0 := by
    intro h0
    have h0' : Pᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0'
    have hlin : ∑ r : Fin N, u r • b r = 0 := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hb_eq]
      have h := congrFun hu_mul c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P, Matrix.of_apply, Pi.zero_apply] at h
      simpa [mul_comm] using h
    have hu0 : ∀ r, u r = 0 := fun r => by
      have := Fintype.linearIndependent_iff.mp b.linearIndependent u hlin r
      exact this
    exact hu_ne (funext hu0)
  let Ppoly : Matrix (Fin N) (Fin N) K[X] := P.map C
  have hPpoly_det : Ppoly.det = C P.det := (RingHom.map_det C P).symm
  have hPM_dvd : ∀ r : Fin N, (r : ℕ) < k → ∀ j : Fin N,
      (X - C s₀) ∣ (Ppoly * M) r j := by
    intro r hr j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Matrix.mul_apply,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Ppoly, Matrix.map_apply, Polynomial.eval_mul,
      Polynomial.eval_C, P, Matrix.of_apply, w, dite_eq_left hr]
    exact hv_ker ⟨r, hr⟩ j
  have hdet_dvd : (X - C s₀) ^ k ∣ (Ppoly * M).det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    have h1 : (X - C s₀) ^ k ∣ ∏ r : Fin N, (Ppoly * M) r (σ⁻¹ r) := by
      have hcard : (Finset.univ.filter (fun r : Fin N => (r : ℕ) < k)).card = k := by
        let emb : Fin k → Fin N := fun i => ⟨i, by omega⟩
        have heq : Finset.univ.filter (fun r : Fin N => (r : ℕ) < k) =
            Finset.univ.image emb := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro h; exact ⟨⟨r, h⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [heq, Finset.card_image_of_injective _ (show Function.Injective emb from
          fun a b h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)), Finset.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.filter_subset (fun r : Fin N => (r : ℕ) < k) Finset.univ))
      exact Finset.prod_dvd_prod_of_dvd _ _ fun r hr => hPM_dvd r (Finset.mem_filter.mp hr).2 (σ⁻¹ r)
    have hprod_eq : ∏ i : Fin N, (Ppoly * M) (σ i) i = ∏ r : Fin N, (Ppoly * M) r (σ⁻¹ r) := by
      have h := Equiv.prod_comp σ (fun r : Fin N => (Ppoly * M) r (σ⁻¹ r))
      simpa using h
    rw [hprod_eq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact h1
    · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul, dvd_neg]; exact h1
  rw [Matrix.det_mul, hPpoly_det] at hdet_dvd
  obtain ⟨Q, hQ⟩ := hdet_dvd
  refine ⟨C P.det⁻¹ * Q, ?_⟩
  have h1 := congrArg (fun p : K[X] => C P.det⁻¹ * p) hQ
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hP_det_ne, map_one, one_mul] at h1
  rw [h1]; ring

/-- **Bihomogeneous Bézout Bound**: For `f, g : K[X][X]` with `f.natDegree ≤ m`, `g.natDegree ≤ n`,
`s`-degrees bounded by `d₁, d₂`, `polyResultant f g m n ≠ 0`, and no common vertical line factor
(`∀ s₀, f(s₀, ·) ≠ 0 ∨ g(s₀, ·) ≠ 0`), any finite set `S : Finset (K × K)`
of common roots of `f` and `g` has `S.card ≤ n * d₁ + m * d₂`. -/
theorem common_roots_card_le {K : Type*} [Field K] {f g : K[X][X]} {m n d₁ d₂ : ℕ}
    (hf_deg : f.natDegree ≤ m) (hg_deg : g.natDegree ≤ n)
    (hf_s : ∀ k, (f.coeff k).natDegree ≤ d₁) (hg_s : ∀ k, (g.coeff k).natDegree ≤ d₂)
    (hres : polyResultant f g m n ≠ 0)
    (hno_vert : ∀ s₀ : K, f.map (evalRingHom s₀) ≠ 0 ∨ g.map (evalRingHom s₀) ≠ 0)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, (f.map (evalRingHom p.1)).eval p.2 = 0 ∧ (g.map (evalRingHom p.1)).eval p.2 = 0) :
    S.card ≤ n * d₁ + m * d₂ := by
  classical
  let R := polyResultant f g m n
  let xs : Finset K := S.image Prod.fst
  let fiber (s₀ : K) : Finset K := (S.filter (fun p => p.1 = s₀)).image Prod.snd
  have hcard_S : S.card = ∑ s₀ ∈ xs, (fiber s₀).card := by
    have h1 : S.card = ∑ s₀ ∈ xs, (S.filter (fun p => p.1 = s₀)).card :=
      Finset.card_eq_sum_card_image Prod.fst S
    rw [h1]
    apply Finset.sum_congr rfl
    intro s₀ _
    symm
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 hEq
    have h1' := (Finset.mem_filter.mp hp1).2
    have h2' := (Finset.mem_filter.mp hp2).2
    exact Prod.ext (h1'.trans h2'.symm) hEq
  -- For each `s₀ ∈ xs`, `(X - C s₀) ^ (fiber s₀).card ∣ R`!
  have hdvd_fiber : ∀ s₀ ∈ xs, (X - C s₀) ^ (fiber s₀).card ∣ R := by
    intro s₀ hs₀
    let f₀ : K[X] := f.map (evalRingHom s₀)
    let g₀ : K[X] := g.map (evalRingHom s₀)
    have hf₀_deg : f₀.natDegree ≤ m := Polynomial.natDegree_map_le.trans hf_deg
    have hg₀_deg : g₀.natDegree ≤ n := Polynomial.natDegree_map_le.trans hg_deg
    -- Every `t ∈ fiber s₀` is a common root of `f₀` and `g₀`.
    have hroots : ∀ t ∈ fiber s₀, f₀.eval t = 0 ∧ g₀.eval t = 0 := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hpS, hps⟩ := Finset.mem_filter.mp hp
      subst hps
      exact hS p hpS
    have hne_both : f₀ ≠ 0 ∨ g₀ ≠ 0 := hno_vert s₀
    have hcop_lin : ∀ a b : K, a ≠ b → IsCoprime (X - C a : K[X]) (X - C b) := fun a b hab => by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      exact ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
        have : C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
            C (b - a)⁻¹ * C (b - a) := by simp only [map_sub]; ring
        rw [this, ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
    let P_r : K[X] := ∏ t ∈ fiber s₀, (X - C t)
    have hPr_monic : P_r.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C t)
    have hPr_deg : P_r.natDegree = (fiber s₀).card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C t)]
      simp
    have hPr_dvd_f : P_r ∣ f₀ := by
      refine Finset.prod_dvd_of_coprime ?_ (fun t ht => Polynomial.dvd_iff_isRoot.mpr (hroots t ht).1)
      intro t1 _ t2 _ hne
      exact hcop_lin t1 t2 hne
    have hPr_dvd_g : P_r ∣ g₀ := by
      refine Finset.prod_dvd_of_coprime ?_ (fun t ht => Polynomial.dvd_iff_isRoot.mpr (hroots t ht).2)
      intro t1 _ t2 _ hne
      exact hcop_lin t1 t2 hne
    rcases hPr_dvd_f with ⟨u₀, hu₀⟩
    rcases hPr_dvd_g with ⟨w₀, hw₀⟩
    set k := (fiber s₀).card
    have hu₀_deg : u₀.natDegree ≤ m - k := by
      by_cases hu : u₀ = 0
      · simp [hu]
      · have hnd : f₀.natDegree = P_r.natDegree + u₀.natDegree := by
          rw [hu₀, Polynomial.natDegree_mul hPr_monic.ne_zero hu]
        rw [hPr_deg] at hnd; omega
    have hw₀_deg : w₀.natDegree ≤ n - k := by
      by_cases hw : w₀ = 0
      · simp [hw]
      · have hnd : g₀.natDegree = P_r.natDegree + w₀.natDegree := by
          rw [hw₀, Polynomial.natDegree_mul hPr_monic.ne_zero hw]
        rw [hPr_deg] at hnd; omega
    let v : Fin k → (Fin (n + m) → K) := fun i r =>
      if (r : ℕ) < n then (X ^ (i : ℕ) * w₀).coeff (r : ℕ)
      else (-(X ^ (i : ℕ) * u₀)).coeff ((r : ℕ) - n)
    have hv_ker : ∀ i : Fin k, ∀ j : Fin (n + m),
        ∑ r : Fin (n + m), v i r * ((sylvesterMatrix f g m n) r j).eval s₀ = 0 := by
      intro i
      have hmat : ∀ r j, ((sylvesterMatrix f g m n) r j).eval s₀ = sylvesterMatrix f₀ g₀ m n r j := by
        intro r j
        have h := congrFun (congrFun (sylvesterMatrix_map (evalRingHom s₀) f g m n) r) j
        simpa [f₀, g₀] using h
      simp_rw [hmat]
      rw [left_kernel_sylvester hf₀_deg hg₀_deg (v i)]
      have hA_eq : (∑ r : Fin (n + m), if (r : ℕ) < n then C (v i r) * X ^ (r : ℕ) else 0) =
          X ^ (i : ℕ) * w₀ := by
        apply AddMonoidAlgebra.ext; ext d
        change (∑ r : Fin (n + m), if (r : ℕ) < n then C (v i r) * X ^ (r : ℕ) else 0).coeff d =
          (X ^ (i : ℕ) * w₀).coeff d
        rw [coeff_finset_sum]
        by_cases hd : d < n
        · rw [Finset.sum_eq_single ⟨d, by omega⟩]
          · simp [hd, v]
          · intro r _ hne
            split_ifs with hr
            · rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm))]
            · simp
          · intro h; exact (h (mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · symm
            by_cases hw : w₀ = 0
            · simp [hw]
            · apply coeff_eq_zero_of_natDegree_lt
              have hle : (X ^ (i : ℕ) * w₀).natDegree ≤ (i : ℕ) + w₀.natDegree :=
                (Polynomial.natDegree_mul_le).trans (by simp)
              have hk_le_n : k ≤ n := by
                have := Polynomial.natDegree_le_of_dvd ⟨w₀, hw₀⟩ (by
                  intro hg0; rw [hg0] at hw₀; exact hw ((mul_eq_zero.mp hw₀.symm).resolve_left hPr_monic.ne_zero))
                rw [hPr_deg] at this; omega
              omega
          · intro r _; split_ifs with hr
            · rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
            · simp
      have hB_eq : (∑ r : Fin (n + m), if (r : ℕ) < n then 0 else C (v i r) * X ^ ((r : ℕ) - n)) =
          -(X ^ (i : ℕ) * u₀) := by
        apply AddMonoidAlgebra.ext; ext d
        change (∑ r : Fin (n + m), if (r : ℕ) < n then 0 else C (v i r) * X ^ ((r : ℕ) - n)).coeff d =
          (-(X ^ (i : ℕ) * u₀)).coeff d
        rw [coeff_finset_sum]
        by_cases hd : d < m
        · rw [Finset.sum_eq_single ⟨n + d, by omega⟩]
          · simp [show ¬(n + d < n) by omega, v]
          · intro r _ hne
            split_ifs with hr
            · simp
            · rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext (by dsimp; omega)))]
          · intro h; exact (h (mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · symm
            by_cases hu : u₀ = 0
            · simp [hu]
            · apply coeff_eq_zero_of_natDegree_lt
              have hle : (-(X ^ (i : ℕ) * u₀)).natDegree ≤ (i : ℕ) + u₀.natDegree := by
                rw [Polynomial.natDegree_neg]
                exact (Polynomial.natDegree_mul_le).trans (by simp)
              have hk_le_m : k ≤ m := by
                have := Polynomial.natDegree_le_of_dvd ⟨u₀, hu₀⟩ (by
                  intro hf0; rw [hf0] at hu₀; exact hu ((mul_eq_zero.mp hu₀.symm).resolve_left hPr_monic.ne_zero))
                rw [hPr_deg] at this; omega
              omega
          · intro r _; split_ifs with hr
            · simp
            · rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
      rw [hA_eq, hB_eq, hu₀, hw₀]; ring
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_cases hk0 : k = 0
      · intro i; exact absurd i.isLt (by omega)
      let Q : K[X] := ∑ i : Fin k, C (c i) * X ^ (i : ℕ)
      have hQ_deg : ∀ d, k ≤ d → Q.coeff d = 0 := fun d hd => by
        dsimp only [Q]; rw [coeff_finset_sum]
        apply Finset.sum_eq_zero; intro i _
        rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
      have hQ_coeff : ∀ i : Fin k, Q.coeff (i : ℕ) = c i := fun i => by
        dsimp only [Q]; rw [coeff_finset_sum, Finset.sum_eq_single i]
        · simp
        · intro j _ hne; rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm))]
        · intro h; exact (h (mem_univ _)).elim
      have hQw : Q * w₀ = 0 := by
        by_cases hw : w₀ = 0
        · rw [hw, mul_zero]
        · apply AddMonoidAlgebra.ext; ext d
          change (Q * w₀).coeff d = (0 : K[X]).coeff d
          rw [coeff_zero]
          by_cases hd : d < n
          · have h := congrFun hc ⟨d, by omega⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, hd, ↓reduceIte] at h
            have hQw_eq : (Q * w₀).coeff d = ∑ i : Fin k, c i * (X ^ (i : ℕ) * w₀).coeff d := by
              dsimp only [Q]; rw [Finset.sum_mul, coeff_finset_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [mul_assoc, Polynomial.coeff_C_mul]
            rw [hQw_eq]; exact h
          · apply coeff_eq_zero_of_natDegree_lt
            have hQle : Q.natDegree ≤ k - 1 := by
              by_cases hQ0 : Q = 0
              · simp [hQ0]
              · have : Q.natDegree < k := by
                  rw [Polynomial.natDegree_lt_iff_degree_lt hQ0, Polynomial.degree_lt_iff_coeff_zero]
                  exact hQ_deg
                omega
            have hk_le_n : k ≤ n := by
              have := Polynomial.natDegree_le_of_dvd ⟨w₀, hw₀⟩ (by
                intro hg0; rw [hg0] at hw₀; exact hw ((mul_eq_zero.mp hw₀.symm).resolve_left hPr_monic.ne_zero))
              rw [hPr_deg] at this; omega
            have h1 : (Q * w₀).natDegree ≤ Q.natDegree + w₀.natDegree := Polynomial.natDegree_mul_le
            omega
      have hQu : Q * u₀ = 0 := by
        by_cases hu : u₀ = 0
        · rw [hu, mul_zero]
        · apply AddMonoidAlgebra.ext; ext d
          change (Q * u₀).coeff d = (0 : K[X]).coeff d
          rw [coeff_zero]
          by_cases hd : d < m
          · have h := congrFun hc ⟨n + d, by omega⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
              show ¬(n + d < n) by omega, ↓reduceIte, show n + d - n = d by omega,
              Polynomial.coeff_neg, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
            have hQu_eq : (Q * u₀).coeff d = ∑ i : Fin k, c i * (X ^ (i : ℕ) * u₀).coeff d := by
              dsimp only [Q]; rw [Finset.sum_mul, coeff_finset_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [mul_assoc, Polynomial.coeff_C_mul]
            rw [hQu_eq]; exact h
          · apply coeff_eq_zero_of_natDegree_lt
            have hQle : Q.natDegree ≤ k - 1 := by
              by_cases hQ0 : Q = 0
              · simp [hQ0]
              · have : Q.natDegree < k := by
                  rw [Polynomial.natDegree_lt_iff_degree_lt hQ0, Polynomial.degree_lt_iff_coeff_zero]
                  exact hQ_deg
                omega
            have hk_le_m : k ≤ m := by
              have := Polynomial.natDegree_le_of_dvd ⟨u₀, hu₀⟩ (by
                intro hf0; rw [hf0] at hu₀; exact hu ((mul_eq_zero.mp hu₀.symm).resolve_left hPr_monic.ne_zero))
              rw [hPr_deg] at this; omega
            have h1 : (Q * u₀).natDegree ≤ Q.natDegree + u₀.natDegree := Polynomial.natDegree_mul_le
            omega
      have hQ0 : Q = 0 := by
        rcases hne_both with hfne | hgne
        · have hu_ne : u₀ ≠ 0 := fun h0 => hfne (by rw [hu₀, h0, mul_zero])
          exact (mul_eq_zero.mp hQu).resolve_right hu_ne
        · have hw_ne : w₀ ≠ 0 := fun h0 => hgne (by rw [hw₀, h0, mul_zero])
          exact (mul_eq_zero.mp hQw).resolve_right hw_ne
      intro i; rw [← hQ_coeff i, hQ0, coeff_zero]
    exact pow_sub_C_dvd_det_of_left_kernel (sylvesterMatrix f g m n) s₀ v hv_li hv_ker
  have hprod_dvd : (∏ s₀ ∈ xs, (X - C s₀) ^ (fiber s₀).card) ∣ R := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_fiber
    intro s1 _ s2 _ hne
    have hcop12 : IsCoprime (X - C s1 : K[X]) (X - C s2) := by
      have hne' : s2 - s1 ≠ 0 := sub_ne_zero.mpr hne.symm
      exact ⟨C (s2 - s1)⁻¹, -C (s2 - s1)⁻¹, by
        have : C (s2 - s1)⁻¹ * (X - C s1) + -C (s2 - s1)⁻¹ * (X - C s2) =
            C (s2 - s1)⁻¹ * C (s2 - s1) := by simp only [map_sub]; ring
        rw [this, ← map_mul, inv_mul_cancel₀ hne', map_one]⟩
    exact hcop12.pow_left.pow_right
  have hdeg_prod : (∏ s₀ ∈ xs, (X - C s₀) ^ (fiber s₀).card).natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s₀ _ => (Polynomial.monic_X_sub_C s₀).pow _)]
    rw [hcard_S]
    apply Finset.sum_congr rfl; intro s₀ _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  calc S.card
      = (∏ s₀ ∈ xs, (X - C s₀) ^ (fiber s₀).card).natDegree := hdeg_prod.symm
    _ ≤ R.natDegree := Polynomial.natDegree_le_of_dvd hprod_dvd hres
    _ ≤ n * d₁ + m * d₂ := polyResultant_natDegree_le hf_s hg_s

/-! ### Part 2: Dirichlet Pigeonhole + 2D Lagrange–Gauss Lattice Reduction -/

/-- The `ℓ^∞` norm of a lattice vector `v : Index q`. -/
def maxAbs {q : ℕ} (v : Index q) : ℕ :=
  Finset.univ.sup fun j : Fin q => (ofLex v j).natAbs

/-- Integer dot product on `Index q`. -/
def dotZ {q : ℕ} (u v : Index q) : ℤ :=
  ∑ j : Fin q, ofLex u j * ofLex v j

/-- Squared Euclidean norm on `Index q`. -/
def normSqZ {q : ℕ} (u : Index q) : ℤ := dotZ u u

/-- Squared area (Gram determinant) of two vectors in `Index q`. -/
def gramDetZ {q : ℕ} (u v : Index q) : ℤ :=
  normSqZ u * normSqZ v - (dotZ u v) ^ 2

lemma normSqZ_nonneg {q : ℕ} (u : Index q) : 0 ≤ normSqZ u := by
  unfold normSqZ dotZ
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma normSqZ_eq_zero_iff {q : ℕ} (u : Index q) : normSqZ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin q)), ofLex u j * ofLex u j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp h
    apply ofLex.injective; ext j
    exact mul_self_eq_zero.mp (h0 j (mem_univ j))
  · intro h; subst h; unfold normSqZ dotZ; change ∑ j : Fin q, (0 : ℤ) * 0 = 0; simp

lemma maxAbs_sq_le_normSqZ {q : ℕ} (u : Index q) : ((maxAbs u : ℤ) ^ 2) ≤ normSqZ u := by
  by_cases hq : q = 0
  · subst hq; simp [maxAbs, normSqZ, dotZ]
  · have hne : (Finset.univ : Finset (Fin q)).Nonempty := by
      exact ⟨⟨0, Nat.pos_of_ne_zero hq⟩, mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin q => (ofLex u j).natAbs)
    have hle : ofLex u j₀ * ofLex u j₀ ≤ normSqZ u :=
      Finset.single_le_sum (f := fun j : Fin q => ofLex u j * ofLex u j)
        (fun j _ => mul_self_nonneg _) (mem_univ j₀)
    have hsq : ((maxAbs u : ℤ) ^ 2) = ofLex u j₀ * ofLex u j₀ := by
      rw [maxAbs, hj₀, Int.natAbs_sq, sq]
    linarith

lemma gramDetZ_nonneg {q : ℕ} (u v : Index q) : 0 ≤ gramDetZ u v := by
  unfold gramDetZ normSqZ dotZ
  have h : 0 ≤ ∑ i : Fin q, ∑ j : Fin q, (ofLex u i * ofLex v j - ofLex u j * ofLex v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i : Fin q, ∑ j : Fin q, (ofLex u i * ofLex v j - ofLex u j * ofLex v i) ^ 2 =
      2 * ((∑ i : Fin q, ofLex u i * ofLex u i) * (∑ j : Fin q, ofLex v j * ofLex v j) -
           (∑ i : Fin q, ofLex u i * ofLex v i) ^ 2) := by
    have hexp : ∀ i j : Fin q, (ofLex u i * ofLex v j - ofLex u j * ofLex v i) ^ 2 =
        (ofLex u i * ofLex u i) * (ofLex v j * ofLex v j) +
        (ofLex u j * ofLex u j) * (ofLex v i * ofLex v i) -
        2 * (ofLex u i * ofLex v i) * (ofLex u j * ofLex v j) := fun i j => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin q, ∑ j : Fin q, (ofLex u i * ofLex u i) * (ofLex v j * ofLex v j) =
        (∑ i : Fin q, ofLex u i * ofLex u i) * (∑ j : Fin q, ofLex v j * ofLex v j) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    have h2 : ∑ i : Fin q, ∑ j : Fin q, (ofLex u j * ofLex u j) * (ofLex v i * ofLex v i) =
        (∑ i : Fin q, ofLex u i * ofLex u i) * (∑ j : Fin q, ofLex v j * ofLex v j) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : ∑ i : Fin q, ∑ j : Fin q, 2 * (ofLex u i * ofLex v i) * (ofLex u j * ofLex v j) =
        2 * (∑ i : Fin q, ofLex u i * ofLex v i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, h2, h3]; ring
  linarith

lemma gramDetZ_swap {q : ℕ} (u v : Index q) : gramDetZ v u = gramDetZ u v := by
  unfold gramDetZ normSqZ dotZ
  have hc : (∑ j : Fin q, ofLex v j * ofLex u j) = ∑ j : Fin q, ofLex u j * ofLex v j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hc]; ring

lemma gramDetZ_sub_smul_right {q : ℕ} (u v : Index q) (t : ℤ) :
    gramDetZ u (v - t • u) = gramDetZ u v := by
  unfold gramDetZ normSqZ dotZ
  have h1 : (∑ j : Fin q, ofLex (v - t • u) j * ofLex (v - t • u) j) =
      (∑ j : Fin q, ofLex v j * ofLex v j) - 2 * t * (∑ j : Fin q, ofLex u j * ofLex v j) +
      t ^ 2 * (∑ j : Fin q, ofLex u j * ofLex u j) := by
    have hpt : ∀ j : Fin q, ofLex (v - t • u) j * ofLex (v - t • u) j =
        ofLex v j * ofLex v j - 2 * t * (ofLex u j * ofLex v j) +
        t ^ 2 * (ofLex u j * ofLex u j) := fun j => by
      change (ofLex v j - t * ofLex u j) * (ofLex v j - t * ofLex u j) = _; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : (∑ j : Fin q, ofLex u j * ofLex (v - t • u) j) =
      (∑ j : Fin q, ofLex u j * ofLex v j) - t * (∑ j : Fin q, ofLex u j * ofLex u j) := by
    have hpt : ∀ j : Fin q, ofLex u j * ofLex (v - t • u) j =
        ofLex u j * ofLex v j - t * (ofLex u j * ofLex u j) := fun j => by
      change ofLex u j * (ofLex v j - t * ofLex u j) = _; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2]; ring

lemma gramDetZ_smul_left {q : ℕ} (m : ℤ) (u v : Index q) :
    gramDetZ (m • u) v = m ^ 2 * gramDetZ u v := by
  unfold gramDetZ normSqZ dotZ
  have h1 : (∑ j : Fin q, ofLex (m • u) j * ofLex (m • u) j) =
      m ^ 2 * (∑ j : Fin q, ofLex u j * ofLex u j) := by
    have hpt : ∀ j : Fin q, ofLex (m • u) j * ofLex (m • u) j =
        m ^ 2 * (ofLex u j * ofLex u j) := fun j => by
      change (m * ofLex u j) * (m * ofLex u j) = _; ring
    simp_rw [hpt, ← Finset.mul_sum]
  have h2 : (∑ j : Fin q, ofLex (m • u) j * ofLex v j) =
      m * (∑ j : Fin q, ofLex u j * ofLex v j) := by
    have hpt : ∀ j : Fin q, ofLex (m • u) j * ofLex v j =
        m * (ofLex u j * ofLex v j) := fun j => by
      change (m * ofLex u j) * ofLex v j = _; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [h1, h2]; ring

/-- 2D Lagrange–Gauss reduction on a pair `(u₀, v₀)` in `Index q` with `0 < gramDetZ u₀ v₀`:
produces `(e₁, e₂)` generating the exact same `ℤ`-span with `gramDetZ e₁ e₂ = gramDetZ u₀ v₀`
and `3 * normSqZ e₁ * normSqZ e₂ ≤ 4 * gramDetZ u₀ v₀`. -/
lemma lagrange_gauss_2d {q : ℕ} (u₀ v₀ : Index q) (hpos : 0 < gramDetZ u₀ v₀) :
    ∃ e₁ e₂ : Index q,
      (∃ a₁ a₂ b₁ b₂ : ℤ, u₀ = a₁ • e₁ + a₂ • e₂ ∧ v₀ = b₁ • e₁ + b₂ • e₂) ∧
      gramDetZ e₁ e₂ = gramDetZ u₀ v₀ ∧
      3 * normSqZ e₁ * normSqZ e₂ ≤ 4 * gramDetZ u₀ v₀ := by
  -- Strong induction on `(normSqZ u + normSqZ v).toNat`
  suffices hmain : ∀ S : ℕ, ∀ u v : Index q,
      (normSqZ u + normSqZ v).toNat = S → 0 < gramDetZ u v →
      ∃ e₁ e₂ : Index q,
        (∃ a₁ a₂ b₁ b₂ : ℤ, u = a₁ • e₁ + a₂ • e₂ ∧ v = b₁ • e₁ + b₂ • e₂) ∧
        gramDetZ e₁ e₂ = gramDetZ u v ∧
        3 * normSqZ e₁ * normSqZ e₂ ≤ 4 * gramDetZ u v by
    exact hmain (normSqZ u₀ + normSqZ v₀).toNat u₀ v₀ rfl hpos
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro u v hS hdet
    -- Normalize to `normSqZ u' ≤ normSqZ v'`
    have hstep : ∀ u' v' : Index q,
        (normSqZ u' + normSqZ v').toNat = S → 0 < gramDetZ u' v' →
        normSqZ u' ≤ normSqZ v' →
        ∃ e₁ e₂ : Index q,
          (∃ a₁ a₂ b₁ b₂ : ℤ, u' = a₁ • e₁ + a₂ • e₂ ∧ v' = b₁ • e₁ + b₂ • e₂) ∧
          gramDetZ e₁ e₂ = gramDetZ u' v' ∧
          3 * normSqZ e₁ * normSqZ e₂ ≤ 4 * gramDetZ u' v' := by
      intro u' v' hS' hdet' hle'
      by_cases hred : 2 * |dotZ u' v'| ≤ normSqZ u'
      · refine ⟨u', v', ⟨1, 0, 0, 1, by simp, by simp⟩, rfl, ?_⟩
        have hnu : 0 ≤ normSqZ u' := normSqZ_nonneg u'
        have hsq : 4 * (dotZ u' v') ^ 2 ≤ normSqZ u' * normSqZ u' := by
          have h1 := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ 2 * |dotZ u' v'|) hred
          have hab := sq_abs (dotZ u' v')
          nlinarith only [h1, hab]
        have hsq2 : 4 * (dotZ u' v') ^ 2 ≤ normSqZ u' * normSqZ v' := by
          nlinarith only [hsq, hnu, hle']
        unfold gramDetZ at hdet' ⊢
        linarith only [hsq2]
      · push Not at hred
        let t : ℤ := if 0 < dotZ u' v' then 1 else -1
        have ht_dot : t * dotZ u' v' = |dotZ u' v'| := by
          dsimp only [t]; split_ifs with h
          · rw [one_mul, abs_of_pos h]
          · push Not at h; rw [neg_one_mul, abs_of_nonpos h]
        have ht_sq : t ^ 2 = 1 := by dsimp only [t]; split_ifs <;> norm_num
        let v'' : Index q := v' - t • u'
        have hnv'' : normSqZ v'' = normSqZ v' - 2 * |dotZ u' v'| + normSqZ u' := by
          unfold normSqZ dotZ at *
          have hpt : ∀ j : Fin q, ofLex v'' j * ofLex v'' j =
              ofLex v' j * ofLex v' j - 2 * t * (ofLex u' j * ofLex v' j) +
              t ^ 2 * (ofLex u' j * ofLex u' j) := fun j => by
            change (ofLex v' j - t * ofLex u' j) * (ofLex v' j - t * ofLex u' j) = _; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [ht_sq, one_mul, mul_assoc, ht_dot]
        have hlt_v : normSqZ v'' < normSqZ v' := by linarith only [hnv'', hred]
        have hdet'' : gramDetZ u' v'' = gramDetZ u' v' := gramDetZ_sub_smul_right u' v' t
        have hsum_nn : 0 ≤ normSqZ u' + normSqZ v'' :=
          add_nonneg (normSqZ_nonneg u') (normSqZ_nonneg v'')
        have hsum_lt : (normSqZ u' + normSqZ v'').toNat < S := by omega
        obtain ⟨e₁, e₂, ⟨a₁, a₂, b₁, b₂, hu_eq, hv_eq⟩, hdet_e, hbd_e⟩ :=
          ih _ hsum_lt u' v'' rfl (hdet''.symm ▸ hdet')
        refine ⟨e₁, e₂, ⟨a₁, a₂, b₁ + t * a₁, b₂ + t * a₂, hu_eq, ?_⟩, hdet_e.trans hdet'', hdet'' ▸ hbd_e⟩
        have hv' : v' = v'' + t • u' := by dsimp only [v'']; abel
        rw [hv', hv_eq, hu_eq]
        apply ofLex.injective; ext j
        change b₁ * ofLex e₁ j + b₂ * ofLex e₂ j + t * (a₁ * ofLex e₁ j + a₂ * ofLex e₂ j) =
          (b₁ + t * a₁) * ofLex e₁ j + (b₂ + t * a₂) * ofLex e₂ j
        ring
    by_cases hle : normSqZ u ≤ normSqZ v
    · exact hstep u v hS hdet hle
    · push Not at hle
      have hS' : (normSqZ v + normSqZ u).toNat = S := by rw [add_comm]; exact hS
      have hdet' : 0 < gramDetZ v u := by rw [gramDetZ_swap]; exact hdet
      obtain ⟨e₁, e₂, ⟨a₁, a₂, b₁, b₂, hv_eq, hu_eq⟩, hdet_e, hbd_e⟩ :=
        hstep v u hS' hdet' hle.le
      refine ⟨e₁, e₂, ⟨b₁, b₂, a₁, a₂, hu_eq, hv_eq⟩, ?_, ?_⟩
      · rw [hdet_e, gramDetZ_swap]
      · rwa [gramDetZ_swap] at hbd_e

/-- **Piece 1 (Dirichlet Pigeonhole + Lagrange–Gauss 2D Reduction)**:
For any primitive `a : Index q` with `3 ≤ q` and `2 ≤ maxAbs a`, there exist linearly independent
`e₁, e₂ : Index q` and coprime `α, β : ℤ` such that `a = α • e₁ + β • e₂` and
`(maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) ≤ 5 * q * (maxAbs a : ℝ) ^ ((q - 2 : ℝ) / (q - 1 : ℝ))`. -/
theorem dirichlet_lagrange_gauss {q : ℕ} (hq : 3 ≤ q) {a : Index q}
    (hprim : ∀ d : ℤ, (∀ j : Fin q, d ∣ ofLex a j) → IsUnit d)
    (hA : 2 ≤ maxAbs a) :
    ∃ (e₁ e₂ : Index q) (α β : ℤ),
      a = α • e₁ + β • e₂ ∧
      IsCoprime α β ∧
      0 < gramDetZ e₁ e₂ ∧
      (maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) ≤
        5 * (q : ℝ) * (maxAbs a : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by
  classical
  set A : ℕ := maxAbs a
  have hA_pos : 0 < A := by omega
  have hne_fin : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_fin (fun j : Fin q => (ofLex a j).natAbs)
  have ha₀_abs : (ofLex a j₀).natAbs = A := hj₀.symm
  set a₀ : ℤ := ofLex a j₀
  have ha₀_ne : a₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at ha₀_abs; omega
  have hle_A : ∀ j : Fin q, (ofLex a j).natAbs ≤ A := fun j =>
    Finset.le_sup (f := fun j : Fin q => (ofLex a j).natAbs) (mem_univ j)
  -- Find `N ≥ 1` with `N ^ (q - 1) < A ≤ (N + 1) ^ (q - 1)`
  have hex_N : ∃ N : ℕ, 1 ≤ N ∧ N ^ (q - 1) < A ∧ A ≤ (N + 1) ^ (q - 1) := by
    have hle_pow : ∀ k : ℕ, k ≤ k ^ (q - 1) := fun k =>
      Nat.le_self_pow (by omega : q - 1 ≠ 0) k
    have hex_ge : ∃ M : ℕ, A ≤ M ^ (q - 1) := ⟨A, hle_pow A⟩
    let M := Nat.find hex_ge
    have hM_ge : A ≤ M ^ (q - 1) := Nat.find_spec hex_ge
    have hM_gt1 : 2 ≤ M := by
      by_contra hlt
      have hM1 : M = 0 ∨ M = 1 := by omega
      rcases hM1 with h0 | h1
      · rw [h0, zero_pow (by omega)] at hM_ge; omega
      · rw [h1, one_pow] at hM_ge; omega
    refine ⟨M - 1, by omega, ?_, ?_⟩
    · exact lt_of_not_ge (Nat.find_min hex_ge (by omega : M - 1 < M))
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)]
  obtain ⟨N, hN1, hN_lt, hN_ge⟩ := hex_N
  have hN_pos : 0 < N := by omega
  -- Pigeonhole on `k : Fin (N ^ (q - 1) + 1)` mapped into `{j : Fin q // j ≠ j₀} → Fin N`
  let sgn : ℤ := if 0 < a₀ then 1 else -1
  have hsgn_mul : sgn * a₀ = (A : ℤ) := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, ← ha₀_abs, Int.natAbs_of_nonneg h.le]
    · push Not at h
      have hlt : a₀ < 0 := lt_of_le_of_ne h ha₀_ne
      rw [neg_one_mul, ← ha₀_abs, Int.ofNat_natAbs_of_nonpos hlt.le]
  let rem (k : ℕ) (j : Fin q) : ℤ := ((k : ℤ) * (sgn * ofLex a j)) % (A : ℤ)
  have hrem_nn : ∀ k j, 0 ≤ rem k j := fun k j => Int.emod_nonneg _ (by exact_mod_cast hA_pos.ne')
  have hrem_lt : ∀ k j, rem k j < (A : ℤ) := fun k j => Int.emod_lt_of_pos _ (by exact_mod_cast hA_pos)
  let box : Fin (N ^ (q - 1) + 1) → ({j : Fin q // j ≠ j₀} → Fin N) := fun k j =>
    ⟨((rem k.val j.1).toNat * N) / A, by
      rw [Nat.div_lt_iff_lt_mul hA_pos, mul_comm N A]
      have hlt : (rem k.val j.1).toNat < A := by
        have := hrem_lt k.val j.1; omega
      exact Nat.mul_lt_mul_of_pos_right hlt hN_pos⟩
  have hcard_lt : Fintype.card ({j : Fin q // j ≠ j₀} → Fin N) < Fintype.card (Fin (N ^ (q - 1) + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcard_sub : Fintype.card {j : Fin q // j ≠ j₀} = q - 1 := by
      have h := Fintype.card_subtype_compl (fun j : Fin q => j = j₀)
      simp only [Fintype.card_fin, Fintype.card_unique] at h
      omega
    rw [hcard_sub]; omega
  obtain ⟨k₁, k₂, hkne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  wlog hk_lt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
  · exact this k₂ k₁ hkne.symm hbox_eq.symm (by omega)
  let m : ℤ := (k₂ : ℤ) - (k₁ : ℤ)
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hm_lt : m < (A : ℤ) := by
    have hk2_le : (k₂ : ℕ) ≤ N ^ (q - 1) := by omega
    dsimp only [m]; omega
  let quot_ (k : ℕ) (j : Fin q) : ℤ := ((k : ℤ) * (sgn * ofLex a j)) / (A : ℤ)
  let p_fn : Fin q → ℤ := fun j => if j = j₀ then m else quot_ k₂.val j - quot_ k₁.val j
  let u : Index q := toLex p_fn
  let v : Index q := m • a - a₀ • u
  -- Bound `|v_j| * N < A` for every `j : Fin q`
  have hv_bd : ∀ j : Fin q, |ofLex v j| * (N : ℤ) < (A : ℤ) := by
    intro j
    by_cases hj : j = j₀
    · rw [hj]
      have hv0 : ofLex v j₀ = 0 := by
        change m * a₀ - a₀ * p_fn j₀ = 0
        simp [p_fn]; ring
      rw [hv0, abs_zero, zero_mul]; exact_mod_cast hA_pos
    · have hbe := congrFun hbox_eq ⟨j, hj⟩
      have hdiv_eq : ((rem k₁.val j).toNat * N) / A = ((rem k₂.val j).toNat * N) / A :=
        congrArg Fin.val hbe
      have hrem_diff : |rem k₂.val j - rem k₁.val j| * (N : ℤ) < (A : ℤ) := by
        set r1 := (rem k₁.val j).toNat
        set r2 := (rem k₂.val j).toNat
        have hr1 : (r1 : ℤ) = rem k₁.val j := Int.toNat_of_nonneg (hrem_nn k₁.val j)
        have hr2 : (r2 : ℤ) = rem k₂.val j := Int.toNat_of_nonneg (hrem_nn k₂.val j)
        set b := (r1 * N) / A
        have hb1_lo : b * A ≤ r1 * N := Nat.div_mul_le_self _ _
        have hb1_hi : r1 * N < (b + 1) * A := by
          have h := Nat.lt_div_mul_add hA_pos (a := r1 * N)
          change r1 * N < b * A + A at h; linarith
        have hb2_lo : b * A ≤ r2 * N := by rw [hdiv_eq]; exact Nat.div_mul_le_self _ _
        have hb2_hi : r2 * N < (b + 1) * A := by
          have h := Nat.lt_div_mul_add hA_pos (a := r2 * N)
          rw [← hdiv_eq] at h
          change r2 * N < b * A + A at h; linarith
        rw [← hr1, ← hr2]
        have h1Z : (b : ℤ) * (A : ℤ) ≤ (r1 : ℤ) * (N : ℤ) := by exact_mod_cast hb1_lo
        have h1Z' : (r1 : ℤ) * (N : ℤ) < ((b : ℤ) + 1) * (A : ℤ) := by exact_mod_cast hb1_hi
        have h2Z : (b : ℤ) * (A : ℤ) ≤ (r2 : ℤ) * (N : ℤ) := by exact_mod_cast hb2_lo
        have h2Z' : (r2 : ℤ) * (N : ℤ) < ((b : ℤ) + 1) * (A : ℤ) := by exact_mod_cast hb2_hi
        have hN_posZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
        rw [show |(r2 : ℤ) - (r1 : ℤ)| * (N : ℤ) = |((r2 : ℤ) - (r1 : ℤ)) * (N : ℤ)| by
          rw [abs_mul, abs_of_pos hN_posZ], abs_lt]
        constructor <;> linarith
      -- Connect `ofLex v j` to `rem k₂ j - rem k₁ j` via `sgn`
      have hdiv_mod1 := Int.mul_ediv_add_emod ((k₁.val : ℤ) * (sgn * ofLex a j)) (A : ℤ)
      have hdiv_mod2 := Int.mul_ediv_add_emod ((k₂.val : ℤ) * (sgn * ofLex a j)) (A : ℤ)
      have hv_sgn : sgn * ofLex v j = rem k₂.val j - rem k₁.val j := by
        have hvj : ofLex v j = m * ofLex a j - a₀ * (quot_ k₂.val j - quot_ k₁.val j) := by
          change m * ofLex a j - a₀ * p_fn j = _
          simp [p_fn, hj]
        rw [hvj, mul_sub, show sgn * (m * ofLex a j) = m * (sgn * ofLex a j) by ring,
          show sgn * (a₀ * (quot_ k₂.val j - quot_ k₁.val j)) = (sgn * a₀) * (quot_ k₂.val j - quot_ k₁.val j) by ring,
          hsgn_mul]
        dsimp only [m, quot_, rem]
        linarith only [hdiv_mod1, hdiv_mod2]
      have habs_eq : |ofLex v j| = |rem k₂.val j - rem k₁.val j| := by
        rw [← hv_sgn, abs_mul]
        have hs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        rw [hs, one_mul]
      rw [habs_eq]; exact hrem_diff
  -- Bound `|u_j| ≤ 2 * m` for every `j : Fin q`
  have hu_bd : ∀ j : Fin q, |ofLex u j| ≤ 2 * m := by
    intro j
    have hv_lt_A : |ofLex v j| < (A : ℤ) := by
      have h1 := hv_bd j
      have hN1' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN1
      have hnn : 0 ≤ |ofLex v j| := abs_nonneg _
      nlinarith only [h1, hN1', hnn]
    have ha_le : |ofLex a j| ≤ (A : ℤ) := by
      have := hle_A j
      rw [← Int.natCast_natAbs]; exact_mod_cast this
    have hvj : a₀ * ofLex u j = m * ofLex a j - ofLex v j := by
      change a₀ * ofLex u j = m * ofLex a j - (m * ofLex a j - a₀ * ofLex u j); ring
    have habs_au : (A : ℤ) * |ofLex u j| < (2 * m) * (A : ℤ) + (A : ℤ) := by
      have h1 : |a₀ * ofLex u j| = (A : ℤ) * |ofLex u j| := by
        rw [abs_mul, ← Int.natCast_natAbs, ha₀_abs]
      rw [← h1, hvj]
      have htri : |m * ofLex a j - ofLex v j| ≤ |m * ofLex a j| + |ofLex v j| := abs_sub _ _
      have hma : |m * ofLex a j| ≤ m * (A : ℤ) := by
        rw [abs_mul, abs_of_pos (by omega : 0 < m)]
        exact mul_le_mul_of_nonneg_left ha_le (by omega)
      nlinarith only [htri, hma, hv_lt_A, hm_pos, hA_pos]
    have hA_pos' : (0 : ℤ) < (A : ℤ) := by exact_mod_cast hA_pos
    nlinarith only [habs_au, hA_pos']
  -- Bound `normSqZ u ≤ 4 * q * m^2` and `N^2 * normSqZ v ≤ q * A^2`
  have hnu_bd : normSqZ u ≤ 4 * (q : ℤ) * m ^ 2 := by
    unfold normSqZ dotZ
    calc ∑ j : Fin q, ofLex u j * ofLex u j
        ≤ ∑ _j : Fin q, (2 * m) ^ 2 := by
          apply Finset.sum_le_sum; intro j _
          have h := hu_bd j
          have hsq := mul_self_le_mul_self (abs_nonneg _) h
          rw [← sq, sq_abs] at hsq
          nlinarith only [hsq]
      _ = (q : ℤ) * (2 * m) ^ 2 := by simp
      _ = 4 * (q : ℤ) * m ^ 2 := by ring
  have hnv_bd : (N : ℤ) ^ 2 * normSqZ v ≤ (q : ℤ) * (A : ℤ) ^ 2 := by
    unfold normSqZ dotZ
    rw [Finset.mul_sum]
    calc ∑ j : Fin q, (N : ℤ) ^ 2 * (ofLex v j * ofLex v j)
        ≤ ∑ _j : Fin q, (A : ℤ) ^ 2 := by
          apply Finset.sum_le_sum; intro j _
          have h := (hv_bd j).le
          have hsq := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ |ofLex v j| * (N : ℤ)) h
          have hab := sq_abs (ofLex v j)
          nlinarith only [hsq, hab]
      _ = (q : ℤ) * (A : ℤ) ^ 2 := by simp
  -- Bound `N^2 * gramDetZ a u ≤ 4 * q^2 * A^2`
  have hgram_eq : m ^ 2 * gramDetZ a u = gramDetZ v u := by
    rw [← gramDetZ_smul_left m a u]
    have hv_eq : v = m • a - a₀ • u := rfl
    rw [hv_eq, gramDetZ_swap u (m • a), gramDetZ_swap u (m • a - a₀ • u),
      gramDetZ_sub_smul_right u (m • a) a₀]
  have hgram_bd : (N : ℤ) ^ 2 * gramDetZ a u ≤ 4 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2 := by
    have h1 : gramDetZ v u ≤ normSqZ v * normSqZ u := by
      unfold gramDetZ; linarith only [sq_nonneg (dotZ v u)]
    have h2 : m ^ 2 * ((N : ℤ) ^ 2 * gramDetZ a u) ≤ m ^ 2 * (4 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2) := by
      calc m ^ 2 * ((N : ℤ) ^ 2 * gramDetZ a u)
          = (N : ℤ) ^ 2 * (m ^ 2 * gramDetZ a u) := by ring
        _ = (N : ℤ) ^ 2 * gramDetZ v u := by rw [hgram_eq]
        _ ≤ (N : ℤ) ^ 2 * (normSqZ v * normSqZ u) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ((N : ℤ) ^ 2 * normSqZ v) * normSqZ u := by ring
        _ ≤ ((q : ℤ) * (A : ℤ) ^ 2) * (4 * (q : ℤ) * m ^ 2) :=
            mul_le_mul hnv_bd hnu_bd (normSqZ_nonneg u) (by positivity)
        _ = m ^ 2 * (4 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2) := by ring
    have hm2_pos : (0 : ℤ) < m ^ 2 := by positivity
    nlinarith only [h2, hm2_pos]
  -- Prove `0 < gramDetZ a u`
  have hgram_pos : 0 < gramDetZ a u := by
    have hnn := gramDetZ_nonneg a u
    by_contra hle0
    have h0 : gramDetZ a u = 0 := by omega
    have hvu0 : gramDetZ v u = 0 := by rw [← hgram_eq, h0, mul_zero]
    -- From `gramDetZ v u = 0`, every `2×2` minor `v_i u_j - v_j u_i = 0`!
    have hminors : ∀ i j : Fin q, ofLex v i * ofLex u j - ofLex v j * ofLex u i = 0 := by
      have hid : ∑ i : Fin q, ∑ j : Fin q, (ofLex v i * ofLex u j - ofLex v j * ofLex u i) ^ 2 =
          2 * gramDetZ v u := by
        unfold gramDetZ normSqZ dotZ
        have hexp : ∀ i j : Fin q, (ofLex v i * ofLex u j - ofLex v j * ofLex u i) ^ 2 =
            (ofLex v i * ofLex v i) * (ofLex u j * ofLex u j) +
            (ofLex v j * ofLex v j) * (ofLex u i * ofLex u i) -
            2 * (ofLex v i * ofLex u i) * (ofLex v j * ofLex u j) := fun i j => by ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin q, ∑ j : Fin q, (ofLex v i * ofLex v i) * (ofLex u j * ofLex u j) =
            (∑ i : Fin q, ofLex v i * ofLex v i) * (∑ j : Fin q, ofLex u j * ofLex u j) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        have h2 : ∑ i : Fin q, ∑ j : Fin q, (ofLex v j * ofLex v j) * (ofLex u i * ofLex u i) =
            (∑ i : Fin q, ofLex v i * ofLex v i) * (∑ j : Fin q, ofLex u j * ofLex u j) := by
          rw [Finset.sum_comm]; exact h1
        have h3 : ∑ i : Fin q, ∑ j : Fin q, 2 * (ofLex v i * ofLex u i) * (ofLex v j * ofLex u j) =
            2 * (∑ i : Fin q, ofLex v i * ofLex u i) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [h1, h2, h3]; ring
      rw [hvu0, mul_zero] at hid
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _).mp hid
      intro i j
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp (h1 i (mem_univ i)) j (mem_univ j)
      exact sq_eq_zero_iff.mp h2
    have hvj0 : ofLex v j₀ = 0 := by
      change m * a₀ - a₀ * p_fn j₀ = 0; simp [p_fn]; ring
    have huj0 : ofLex u j₀ = m := by change p_fn j₀ = m; simp [p_fn]
    have hv_zero : ∀ j : Fin q, ofLex v j = 0 := fun j => by
      have hm0 := hminors j j₀
      rw [hvj0, huj0, zero_mul, sub_zero] at hm0
      exact (mul_eq_zero.mp hm0).resolve_right (by omega)
    -- Therefore `a₀ ∣ m * a_j` for all `j`, so `a₀ / gcd(a₀, m) ∣ a_j` for all `j`!
    let g : ℤ := (Int.gcd a₀ m : ℤ)
    have hg_pos : 0 < g := by
      have : 0 < Int.gcd a₀ m := Int.gcd_pos_of_ne_zero_left m ha₀_ne
      dsimp only [g]; exact_mod_cast this
    have hg_le_m : g ≤ m := by
      have hdvd_nat : Int.gcd a₀ m ∣ m.natAbs := Nat.gcd_dvd_right a₀.natAbs m.natAbs
      have : Int.gcd a₀ m ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hdvd_nat
      have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
      have : g ≤ (m.natAbs : ℤ) := by dsimp only [g]; exact_mod_cast this
      linarith
    have hd_dvd : ∀ j : Fin q, (a₀ / g) ∣ ofLex a j := fun j => by
      have h1 : m * ofLex a j = a₀ * ofLex u j := by
        have := hv_zero j; change m * ofLex a j - a₀ * ofLex u j = 0 at this; linarith
      have hg1 : g ∣ a₀ := Int.gcd_dvd_left a₀ m
      have hg2 : g ∣ m := Int.gcd_dvd_right a₀ m
      obtain ⟨a₀', ha₀'⟩ := hg1
      obtain ⟨m', hm'⟩ := hg2
      have hcop : IsCoprime a₀' m' := by
        have hbez := Int.gcd_eq_gcd_ab a₀ m
        refine ⟨Int.gcdA a₀ m, Int.gcdB a₀ m, ?_⟩
        apply mul_left_cancel₀ hg_pos.ne'
        calc g * (Int.gcdA a₀ m * a₀' + Int.gcdB a₀ m * m')
            = Int.gcdA a₀ m * (g * a₀') + Int.gcdB a₀ m * (g * m') := by ring
          _ = Int.gcdA a₀ m * a₀ + Int.gcdB a₀ m * m := by rw [← ha₀', ← hm']
          _ = a₀ * Int.gcdA a₀ m + m * Int.gcdB a₀ m := by ring
          _ = g := hbez.symm
          _ = g * 1 := (mul_one g).symm
      have hdiv_eq : a₀ / g = a₀' := by rw [ha₀', Int.mul_ediv_cancel_left _ hg_pos.ne']
      rw [hdiv_eq]
      have h2 : a₀' ∣ m' * ofLex a j := by
        refine ⟨ofLex u j, ?_⟩
        apply mul_left_cancel₀ hg_pos.ne'
        calc g * (m' * ofLex a j) = (g * m') * ofLex a j := by ring
          _ = m * ofLex a j := by rw [← hm']
          _ = a₀ * ofLex u j := h1
          _ = (g * a₀') * ofLex u j := by rw [ha₀']
          _ = g * (a₀' * ofLex u j) := by ring
      exact hcop.dvd_of_dvd_mul_left h2
    have hunit : IsUnit (a₀ / g) := hprim (a₀ / g) hd_dvd
    have habs1 : (a₀ / g).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    have hmul_eq : g * (a₀ / g) = a₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_left a₀ m)
    have hA_eq_g : (A : ℤ) = g := by
      have := congrArg Int.natAbs hmul_eq
      rw [Int.natAbs_mul, habs1, mul_one, ha₀_abs] at this
      have hg_abs : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hg_pos.le
      omega
    linarith only [hA_eq_g, hg_le_m, hm_lt]
  -- Apply 2D Lagrange–Gauss reduction to `(a, u)`!
  obtain ⟨e₁, e₂, ⟨α, β, _, _, ha_eq, _⟩, hdet_e, hbd_e⟩ := lagrange_gauss_2d a u hgram_pos
  have hcop_αβ : IsCoprime α β := by
    let g : ℤ := (Int.gcd α β : ℤ)
    have hg_dvd : ∀ j : Fin q, g ∣ ofLex a j := fun j => by
      have haj : ofLex a j = α * ofLex e₁ j + β * ofLex e₂ j := by
        rw [ha_eq]; rfl
      rw [haj]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left α β) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right α β) _)
    have hgu : IsUnit g := hprim g hg_dvd
    have hg1 : Int.gcd α β = 1 := by
      have := Int.isUnit_iff_natAbs_eq.mp hgu
      simpa [g] using this
    exact Int.isCoprime_iff_gcd_eq_one.mpr hg1
  refine ⟨e₁, e₂, α, β, ha_eq, hcop_αβ, hdet_e.symm ▸ hgram_pos, ?_⟩
  -- Convert `3 * normSqZ e₁ * normSqZ e₂ ≤ 4 * gramDetZ a u` and `N^2 * gramDetZ a u ≤ 4 q^2 A^2` into the real bound!
  have hqR_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hAR_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have h2N_ge : (A : ℝ) ^ ((1 : ℝ) / ((q : ℝ) - 1)) ≤ 2 * (N : ℝ) := by
    have h1 : (A : ℝ) ≤ (2 * (N : ℝ)) ^ (q - 1) := by
      have hle2N : N + 1 ≤ 2 * N := by omega
      have hpow : (N + 1) ^ (q - 1) ≤ (2 * N) ^ (q - 1) := Nat.pow_le_pow_left hle2N _
      have := hN_ge.trans hpow
      exact_mod_cast this
    have h2 : ((A : ℝ) ^ ((1 : ℝ) / ((q : ℝ) - 1))) ^ ((q : ℝ) - 1) ≤
        (2 * (N : ℝ)) ^ ((q : ℝ) - 1) := by
      rw [← Real.rpow_mul hAR_pos.le, one_div_mul_cancel hqR_pos.ne', Real.rpow_one]
      have hcast : ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hcast, Real.rpow_natCast]
      exact h1
    exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hqR_pos).mp h2
  have hprod_sq_R : ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2 ≤
      (5 * (q : ℝ) * (A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ 2 := by
    have h1 : ((maxAbs e₁ : ℤ) ^ 2) * ((maxAbs e₂ : ℤ) ^ 2) ≤ normSqZ e₁ * normSqZ e₂ :=
      mul_le_mul (maxAbs_sq_le_normSqZ e₁) (maxAbs_sq_le_normSqZ e₂) (sq_nonneg _) (normSqZ_nonneg e₁)
    have h2 : 3 * (N : ℤ) ^ 2 * (((maxAbs e₁ : ℤ) ^ 2) * ((maxAbs e₂ : ℤ) ^ 2)) ≤
        16 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2 := by
      calc 3 * (N : ℤ) ^ 2 * (((maxAbs e₁ : ℤ) ^ 2) * ((maxAbs e₂ : ℤ) ^ 2))
          ≤ 3 * (N : ℤ) ^ 2 * (normSqZ e₁ * normSqZ e₂) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (N : ℤ) ^ 2 * (3 * normSqZ e₁ * normSqZ e₂) := by ring
        _ ≤ (N : ℤ) ^ 2 * (4 * gramDetZ a u) :=
            mul_le_mul_of_nonneg_left hbd_e (sq_nonneg _)
        _ = 4 * ((N : ℤ) ^ 2 * gramDetZ a u) := by ring
        _ ≤ 4 * (4 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2) :=
            mul_le_mul_of_nonneg_left hgram_bd (by norm_num)
        _ = 16 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2 := by ring
    have h2R : 3 * (N : ℝ) ^ 2 * ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2 ≤
        16 * (q : ℝ) ^ 2 * (A : ℝ) ^ 2 := by
      have h2' : (3 * (N : ℤ) ^ 2 * (((maxAbs e₁ : ℤ) ^ 2) * ((maxAbs e₂ : ℤ) ^ 2)) : ℝ) ≤
          (16 * (q : ℤ) ^ 2 * (A : ℤ) ^ 2 : ℝ) := by exact_mod_cast h2
      push_cast at h2'
      linarith only [h2']
    have hN2_ge : (A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) / 4 ≤ (N : ℝ) ^ 2 := by
      have hsq : ((A : ℝ) ^ ((1 : ℝ) / ((q : ℝ) - 1))) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2N_ge 2
      have hrp : ((A : ℝ) ^ ((1 : ℝ) / ((q : ℝ) - 1))) ^ 2 = (A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hAR_pos.le]
        congr 1; push_cast; ring
      rw [hrp] at hsq; linarith only [hsq]
    have hA_split : (A : ℝ) ^ (2 : ℕ) =
        (A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) * ((A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ 2 := by
      rw [← Real.rpow_natCast (A : ℝ) 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hAR_pos.le, ← Real.rpow_add hAR_pos]
      congr 1; push_cast; field_simp [hqR_pos.ne']; ring
    have hApow_pos : 0 < (A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) := Real.rpow_pos_of_pos hAR_pos _
    have h3 : (3 / 4 : ℝ) * (A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) *
        ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2 ≤
        16 * (q : ℝ) ^ 2 * ((A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) *
          ((A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ 2) := by
      calc (3 / 4 : ℝ) * (A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) *
              ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2
          = 3 * ((A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) / 4) *
              ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2 := by ring
        _ ≤ 3 * (N : ℝ) ^ 2 * ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2 := by
            gcongr
        _ ≤ 16 * (q : ℝ) ^ 2 * (A : ℝ) ^ 2 := h2R
        _ = 16 * (q : ℝ) ^ 2 * ((A : ℝ) ^ ((2 : ℝ) / ((q : ℝ) - 1)) *
              ((A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ 2) := by
            rw [hA_split]
    have h4 : (3 / 4 : ℝ) * ((maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ)) ^ 2 ≤
        16 * (q : ℝ) ^ 2 * ((A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ 2 := by
      nlinarith only [h3, hApow_pos]
    have hrhs_nn : 0 ≤ (q : ℝ) ^ 2 * ((A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ 2 := by positivity
    nlinarith only [h4, hrhs_nn]
  have h1_nn : 0 ≤ (maxAbs e₁ : ℝ) * (maxAbs e₂ : ℝ) := by positivity
  have h2_nn : 0 ≤ 5 * (q : ℝ) * (A : ℝ) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by positivity
  nlinarith only [hprod_sq_R, h1_nn, h2_nn]

end Manuscript.D26
