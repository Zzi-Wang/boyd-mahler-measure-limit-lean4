module

public import Boyd.Specialization.BalancedPairs
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

@[expose] public section

open Module AddMonoidAlgebra
noncomputable section
namespace FirstLimit.Sparse

abbrev Ordinary (ι : Type) := AddMonoidAlgebra ℤ (ι → ℕ)
abbrev Laurent (ι : Type) := AddMonoidAlgebra ℤ (ι → ℤ)

def castPowers (ι : Type) : (ι → ℕ) →+ (ι → ℤ) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def localMap (ι : Type) := mapDomainRingHom ℤ (castPowers ι)

theorem local_inj (ι : Type) : Function.Injective (localMap ι) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b h
  funext i
  have he := congrFun h i
  exact Int.ofNat_injective he

def denominators (ι : Type) : Submonoid (Ordinary ι) where
  carrier := {p | IsUnit (localMap ι p)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change IsUnit (localMap ι (a*b))
    rw [map_mul]
    exact IsUnit.mul ha hb

theorem clear {ι : Type} (P : Laurent ι) :
    ∃ u : Ordinary ι, ∃ d : denominators ι, P * localMap ι d.val = localMap ι u := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,1,by simp⟩
  | add x y hx hy =>
    obtain ⟨u,d,hu⟩ := hx
    obtain ⟨v,c,hv⟩ := hy
    refine ⟨u*c.val+v*d.val,d*c,?_⟩
    rw [Submonoid.coe_mul,map_mul,add_mul,← mul_assoc,hu,mul_left_comm y,
      hv,map_add,map_mul,map_mul,mul_comm (localMap ι v)]
  | single m r =>
    let a := fun i => (m i).toNat
    let b := fun i => (-(m i)).toNat
    have hb : single b (1:ℤ) ∈ denominators ι := by
      change IsUnit (AddMonoidAlgebra.mapDomain (castPowers ι) (single b (1:ℤ)))
      rw [mapDomain_single]
      apply isUnit_iff_exists_inv.mpr
      refine ⟨single (-(castPowers ι b)) 1,?_⟩
      rw [single_mul_single,add_neg_cancel,mul_one]
      rfl
    refine ⟨single a r,⟨_,hb⟩,?_⟩
    change single m r * AddMonoidAlgebra.mapDomain (castPowers ι) (single b (1:ℤ)) =
      AddMonoidAlgebra.mapDomain (castPowers ι) (single a r)
    rw [mapDomain_single,mapDomain_single,single_mul_single,mul_one]
    congr 1
    funext i
    change m i + ((-m i).toNat:ℤ) = ((m i).toNat:ℤ)
    omega

theorem laurent_ufd (ι : Type) [Fintype ι] : UniqueFactorizationMonoid (Laurent ι) := by
  let eqv : MvPolynomial ι ℤ ≃ₐ[ℤ] Ordinary ι :=
    AddMonoidAlgebra.domCongr ℤ ℤ Finsupp.addEquivFunOnFinite
  let _ : UniqueFactorizationMonoid (Ordinary ι) :=
    eqv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let _ := (localMap ι).toAlgebra
  have h : IsLocalization (denominators ι) (Laurent ι) := by
    refine ⟨⟨fun y => y.property, fun z => ?_, ?_⟩⟩
    · obtain ⟨u,d,he⟩ := clear z
      exact ⟨⟨u,d⟩,he⟩
    · intro x y he
      exact ⟨1,by rw [local_inj ι he]⟩
  exact UniqueFactorizationMonoid.of_isLocalization (denominators ι) (Laurent ι)

theorem lattice_ufd {R : ℕ} {e : ℕ → Positions R → ℕ} (hs : stable e) :
    UniqueFactorizationMonoid (AlgebraZ e) := by
  let _ := free_lattice hs
  let eqv := AddMonoidAlgebra.domCongr ℤ ℤ (Module.finBasis ℤ (Lattice e)).equivFun.toAddEquiv
  exact eqv.symm.toMulEquiv.uniqueFactorizationMonoid (laurent_ufd _)

end FirstLimit.Sparse
