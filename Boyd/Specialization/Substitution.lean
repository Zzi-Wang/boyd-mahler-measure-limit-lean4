module

public import Boyd.Specialization.RelationLattice

@[expose] public section

open Polynomial Filter Finset
open scoped Polynomial
noncomputable section
namespace FirstLimit.Sparse
variable {R : ℕ} {e : ℕ → Positions R → ℕ}

abbrev AlgebraZ (e : ℕ → Positions R → ℕ) := AddMonoidAlgebra ℤ (Lattice e)
def Φ (e : ℕ → Positions R → ℕ) (k : ℕ) : AlgebraZ e →+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (spec e k).toAddMonoidHom

theorem sep_on (hs : stable e) (S : Finset (Lattice e)) :
    ∀ᶠ k in atTop, Set.InjOn (spec e k) (S:Set (Lattice e)) := by
  have h : ∀ᶠ k in atTop, ∀ x ∈ (S:Set (Lattice e)), ∀ y ∈ (S:Set (Lattice e)),
      spec e k x = spec e k y → x = y := by
    rw [eventually_all_finite S.finite_toSet]
    intro x _
    rw [eventually_all_finite S.finite_toSet]
    intro y _
    by_cases he : x = y
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [avoids hs (x-y) (sub_ne_zero.mpr he)] with k hk hxy
    rw [map_sub,hxy,sub_self] at hk
    contradiction
  exact h.mono fun _ hk _ hx _ hy => hk _ hx _ hy

theorem separates_nonzero (hs : stable e) (U : AlgebraZ e) (hu : U ≠ 0) :
    ∀ᶠ k in atTop, Φ e k U ≠ 0 := by
  filter_upwards [sep_on hs U.coeff.support] with k hk
  have eq : (Φ e k U).coeff.support = U.coeff.support.image (spec e k) :=
    Finsupp.mapDomain_support_of_injOn U.coeff hk
  intro hz
  rw [hz] at eq
  have he : U.coeff = 0 := by
    apply Finsupp.support_eq_empty.mp
    simpa using eq.symm
  exact hu (by ext; simp [he])

theorem lift_identity (hs : stable e) {U V : AlgebraZ e}
    (h : ∀ᶠ k in atTop, Φ e k U = Φ e k V) : U = V := by
  by_contra hne
  obtain ⟨k,hk,he⟩ := ((separates_nonzero hs _ (sub_ne_zero.mpr hne)).and h).exists
  rw [map_sub,he,sub_self] at hk
  contradiction

def multivar (e : ℕ → Positions R → ℕ) (c : Positions R → ℤ) (b : Bool) : AlgebraZ e :=
  ∑ i : Fin R, AddMonoidAlgebra.single (tag e (b,i)) (c (b,i))

def output (e : ℕ → Positions R → ℕ) (c : Positions R → ℤ) (b : Bool) (k : ℕ) :=
  readWord (fun r => c (b,r)) (fun r => e k (b,r))

theorem specializes (e : ℕ → Positions R → ℕ) (c : Positions R → ℤ) :
    ∀ᶠ k in atTop, ∀ b, Φ e k (multivar e c b) = toLaurent (output e c b k) := by
  filter_upwards [tag_eval e] with k hk b
  unfold multivar output readWord
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change AddMonoidAlgebra.mapDomain (spec e k) (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single,hk, LaurentPolynomial.single_eq_C_mul_T,
      _root_.map_mul, toLaurent_C,toLaurent_X_pow]

end FirstLimit.Sparse
