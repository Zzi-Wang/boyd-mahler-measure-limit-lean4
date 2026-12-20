module

public import Boyd.Curves.GenericPoint

@[expose] public section

/-!
# Evaluation on a two-dimensional monomial section
-/

open Polynomial Finset
open scoped Polynomial
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

variable {K : Type} [Field K] {q : ℕ}

theorem dot_combination (v u w : Index q) (a b : ℤ) :
    dotZ v (a • u + b • w) = a * dotZ v u + b * dotZ v w := by
  change (∑ i : Fin q, ofLex v i * (a * ofLex u i + b * ofLex w i)) =
    a * (∑ i : Fin q, ofLex v i * ofLex u i) + b * (∑ i : Fin q, ofLex v i * ofLex w i)
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem nonzero_combination {u w : Index q} (hg : 0 < gramDetZ u w)
    (r s : ℤ) (hr : r ≠ 0) : r • u + s • w ≠ 0 := by
  intro hz
  have h : r • u = (-s) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz
  have hp : 0 < gramDetZ (r • u) w := by
    rw [gramDetZ_smul_left]
    exact mul_pos (sq_pos_of_ne_zero hr) hg
  rw [h, gramDetZ_smul_left, show gramDetZ w w = 0 by unfold gramDetZ normSqZ; ring,
    mul_zero] at hp
  exact lt_irrefl _ hp

/-- Laurent evaluation on the section with columns u and w. -/
def planePoint (u w : Index q) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    Laurent (Index q) →+* K :=
  (AddMonoidAlgebra.lift ℤ K (Index q)
    { toFun := fun v => x ^ exponentHom u v.toAdd * y ^ exponentHom w v.toAdd
      map_one' := by
        change x ^ exponentHom u 0 * y ^ exponentHom w 0 = 1
        simp
      map_mul' := by
        intro a b
        change x ^ exponentHom u (a.toAdd + b.toAdd) * y ^ exponentHom w (a.toAdd + b.toAdd) =
          x ^ exponentHom u a.toAdd * y ^ exponentHom w a.toAdd *
            (x ^ exponentHom u b.toAdd * y ^ exponentHom w b.toAdd)
        rw [map_add,map_add,zpow_add₀ hx,zpow_add₀ hy]
        ring }).toRingHom

theorem planePoint_single (u w : Index q) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (v : Index q) (r : ℤ) :
    planePoint u w hx hy (AddMonoidAlgebra.single v r) =
      (r : K) * x ^ dotZ v u * y ^ dotZ v w := by
  rw [planePoint, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AddMonoidAlgebra.lift_single, zsmul_eq_mul, mul_assoc]
  rfl

theorem planePoint_var (u w : Index q) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (i : Fin q) :
    planePoint u w hx hy (torusVar i) = x ^ ofLex u i * y ^ ofLex w i := by
  rw [torusVar_eq, planePoint_single, Int.cast_one, one_mul]
  change x ^ exponentHom u _ * y ^ exponentHom w _ = _
  rw [exponentHom_of_basis, exponentHom_of_basis]

theorem planePoint_apply (u w : Index q) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (P : Laurent (Index q)) :
    planePoint u w hx hy P =
      ∑ v ∈ P.coeff.support, (P.coeff v : K) * x ^ dotZ v u * y ^ dotZ v w := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum, map_sum]
  exact sum_congr rfl fun v _ => planePoint_single _ _ _ _ _ _

theorem planePoint_zero_iff [Algebra ℚ K] (u w : Index q)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (P : Laurent (Index q)) :
    planePoint u w hx hy P = 0 ↔ planeEval x y (planePolynomial P u w) = 0 := by
  rw [planePoint_apply, planeEval_eq, planePolynomial_eval P u w hx hy, mul_eq_zero,
    or_iff_right (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))]

theorem section_at_point {a u w : Index q} {α β : ℤ} (ha : a = α • u + β • w)
    (ξ : Kˣ) (v : Index q) (r : ℤ) :
    planePoint u w (zpow_ne_zero α ξ.ne_zero) (zpow_ne_zero β ξ.ne_zero)
      (AddMonoidAlgebra.single v r) = (r : K) * (ξ : K) ^ dotZ v a := by
  rw [planePoint_single, ha, dot_combination, zpow_add₀ ξ.ne_zero, zpow_mul, zpow_mul, mul_assoc]

theorem vertical_translate [Algebra ℚ K]
    {a u w : Index q} {α β : ℤ} (ha : a = α • u + β • w)
    (ξ : Kˣ) {e : ℚ[X][X]} (hdeg : e.natDegree = 0)
    (hz : planeEval ((ξ : K)^α) ((ξ : K)^β) e = 0)
    {P : Laurent (Index q)} (hd : e ∣ planePolynomial P u w) (t : Kˣ) :
    (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v w) = 0 := by
  have hzero : planeEval ((ξ : K)^α) ((ξ : K)^β * (t : K)) e = 0 := by
    rw [eq_C_of_natDegree_eq_zero hdeg] at hz ⊢
    simpa only [planeEval, coe_eval₂RingHom, eval₂_C] using hz
  have hdiv : planeEval ((ξ : K)^α) ((ξ : K)^β * (t : K)) (planePolynomial P u w) = 0 := by
    obtain ⟨f,hf⟩ := hd
    rw [hf,map_mul,hzero,zero_mul]
  have he := (planePoint_zero_iff u w (zpow_ne_zero α ξ.ne_zero)
    (mul_ne_zero (zpow_ne_zero β ξ.ne_zero) t.ne_zero) P).mpr hdiv
  rw [planePoint_apply] at he
  refine Eq.trans (sum_congr rfl fun v _ => ?_) he
  rw [ha,dot_combination,zpow_add₀ ξ.ne_zero,zpow_mul,zpow_mul,mul_zpow]
  ring

end Manuscript.D26
