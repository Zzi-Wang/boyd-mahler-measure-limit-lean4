module

public import Boyd.Specialization.Substitution

@[expose] public section

open Polynomial Filter Finset
open scoped Polynomial
noncomputable section
namespace FirstLimit.Sparse

def invert {G : Type} [AddCommGroup G] : AddMonoidAlgebra ℤ G →+* AddMonoidAlgebra ℤ G :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (-AddMonoidHom.id G)

theorem invert_twice {G : Type} [AddCommGroup G] (p : AddMonoidAlgebra ℤ G) :
    invert (invert p) = p := by
  let n := -AddMonoidHom.id G
  have he : n.comp n = AddMonoidHom.id G := by ext; simp [n]
  have h := AddMonoidAlgebra.mapDomainRingHom_comp (R:=ℤ) n n
  rw [he] at h
  have hh := DFunLike.congr_fun h p
  simpa [invert,n] using hh.symm

variable {R : ℕ} {e : ℕ → Positions R → ℕ}
theorem commute_invert (k : ℕ) (p : AlgebraZ e) :
    Φ e k (invert p) = invert (Φ e k p) := by
  let f := (spec e k).toAddMonoidHom
  have he : f.comp (-AddMonoidHom.id _) = (-AddMonoidHom.id _).comp f := by ext; simp
  have h := AddMonoidAlgebra.mapDomainRingHom_comp (R:=ℤ) f (-AddMonoidHom.id _)
  rw [he,AddMonoidAlgebra.mapDomainRingHom_comp] at h
  exact (DFunLike.congr_fun h p).symm

theorem inv_monomial (n : ℕ) (a : ℤ) :
    invert (toLaurent (C a * X^n)) = LaurentPolynomial.C a * LaurentPolynomial.T (-(n:ℤ)) := by
  rw [_root_.map_mul,toLaurent_C,toLaurent_X_pow,← LaurentPolynomial.single_eq_C_mul_T]
  change AddMonoidAlgebra.mapDomain (fun z : ℤ => -z)
    (AddMonoidAlgebra.single (n:ℤ) a) = _
  rw [AddMonoidAlgebra.mapDomain_single, LaurentPolynomial.single_eq_C_mul_T]

theorem reverse_laurent (P : ℤ[X]) :
    toLaurent P.reverse = invert (toLaurent P) * LaurentPolynomial.T P.natDegree := by
  unfold reverse
  generalize hd : P.natDegree = d
  rw [P.as_sum_support_C_mul_X_pow]
  have hs (f : ℕ → ℤ[X]) :
      reflect d (∑ i ∈ P.support, f i) = ∑ i ∈ P.support, reflect d (f i) :=
    map_sum (show ℤ[X] →+ ℤ[X] from ⟨⟨reflect d,reflect_zero⟩,fun a b => reflect_add a b d⟩) f _
  simp only [_root_.map_sum,hs,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hid : i ≤ d := hd ▸ le_natDegree_of_mem_supp i hi
  rw [inv_monomial,reflect_C_mul_X_pow,revAt_le hid,_root_.map_mul,
    toLaurent_C,toLaurent_X_pow,LaurentPolynomial.mul_T_assoc,Nat.cast_sub hid,sub_eq_neg_add]

theorem balanced_pair {P U V : ℤ[X]} (hp : eligible P) (he : P*V = P.reverse*U) :
    toLaurent U * invert (toLaurent U) = toLaurent V * invert (toLaurent V) := by
  have h := congrArg toLaurent he
  rw [_root_.map_mul,_root_.map_mul,reverse_laurent] at h
  have hi := congrArg invert h
  rw [_root_.map_mul,_root_.map_mul,_root_.map_mul,invert_twice] at hi
  have hT : invert (LaurentPolynomial.T P.natDegree) * LaurentPolynomial.T P.natDegree =
      (1 : LaurentPolynomial ℤ) := by
    change AddMonoidAlgebra.mapDomain (fun z : ℤ => -z)
      (AddMonoidAlgebra.single (P.natDegree:ℤ) (1:ℤ)) * LaurentPolynomial.T _ = _
    rw [AddMonoidAlgebra.mapDomain_single]
    change LaurentPolynomial.T (-(P.natDegree:ℤ)) * LaurentPolynomial.T _ = _
    rw [← LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero]
  have hn : toLaurent P ≠ 0 := (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr hp.1.ne_zero
  have hn' : invert (toLaurent P) ≠ 0 := fun hz => hn (by
    rw [← invert_twice (toLaurent P),hz,map_zero])
  apply mul_left_cancel₀ (mul_ne_zero hn hn')
  calc
    _ = invert (toLaurent P) * LaurentPolynomial.T P.natDegree * toLaurent U *
          (toLaurent P * invert (LaurentPolynomial.T P.natDegree) * invert (toLaurent U)) := by
            conv_lhs => rw [← mul_one (_ * _),← hT]
            ring
    _ = _ := by rw [← h, ← hi]; ring

theorem balanced_limit (hs : stable e) {c : Positions R → ℤ} {P : ℕ → ℤ[X]}
    (hp : ∀ k, eligible (P k))
    (he : ∀ k, P k * output e c false k = (P k).reverse * output e c true k) :
    multivar e c true * invert (multivar e c true) =
      multivar e c false * invert (multivar e c false) := by
  apply lift_identity hs
  filter_upwards [specializes e c] with k hk
  rw [_root_.map_mul,_root_.map_mul,commute_invert,commute_invert,hk,hk]
  exact balanced_pair (hp k) (he k)
end FirstLimit.Sparse
