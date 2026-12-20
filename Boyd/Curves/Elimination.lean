module

public import Boyd.Relations.RankTwo
public import Boyd.Differential.FieldExtensions

@[expose] public section

/-!
# Elimination in the integral Laurent ring
-/

open Polynomial Finset
open scoped Polynomial

noncomputable section
namespace Manuscript.D26
open Manuscript.D23

section Elimination

variable {q : ℕ}

private def mon (u : Index q) : Laurent (Index q) := AddMonoidAlgebra.single u 1

private theorem mon_add (u v : Index q) : mon (u + v) = mon u * mon v := by
  rw [mon, mon, mon, AddMonoidAlgebra.single_mul_single, one_mul]

private theorem mon_pow (u : Index q) (n : ℕ) : mon (n • u) = mon u ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; rfl
  | succ n ih => rw [succ_nsmul, mon_add, ih, pow_succ]

private theorem mon_unit (u : Index q) : IsUnit (mon u) :=
  FirstLimit.single_pm_isUnit (Or.inl rfl) _

private def basisExp (i : Fin q) : Index q := toLex (Pi.single i 1)

/-- The coordinate characters are units even before specialization. -/
def torusVar (i : Fin q) : Laurent (Index q) :=
  AddMonoidAlgebra.single (toLex (Pi.single i 1)) 1

theorem torusVar_unit (i : Fin q) : IsUnit (torusVar i) := mon_unit _

@[simp] theorem torusVar_eq (i : Fin q) :
    torusVar i = AddMonoidAlgebra.single (toLex (Pi.single i 1)) (1 : ℤ) := rfl

/-- Clearing denominators only requires units in the Laurent ring. -/
private theorem clear_monomials {R : Type} [CommRing R]
    (e : R →+* Laurent (Index q)) (h : ∀ i, mon (basisExp i) ∈ Set.range e)
    (P : Laurent (Index q)) :
    ∃ f d : R, IsUnit (e d) ∧ e f = P * e d := by
  let good (p : Laurent (Index q)) := ∃ f d : R, IsUnit (e d) ∧ e f = p * e d
  have image_good (f : R) : good (e f) := ⟨f, 1, by rw [map_one]; exact isUnit_one, by simp⟩
  have mul_good {p r} (hp : good p) (hr : good r) : good (p * r) := by
    obtain ⟨f,d,hd,hf⟩ := hp
    obtain ⟨g,c,hc,hg⟩ := hr
    exact ⟨f*g,d*c,by rw [map_mul]; exact hd.mul hc,by rw [map_mul,map_mul,hf,hg]; ring⟩
  have basis_good (i : Fin q) (a : ℤ) : good (mon (a • basisExp i)) := by
    obtain ⟨f, hf⟩ := h i
    refine ⟨f ^ a.toNat, f ^ (-a).toNat, ?_, ?_⟩
    · rw [map_pow, hf]
      exact (mon_unit _).pow _
    · rw [map_pow, map_pow, hf, ← mon_pow, ← mon_pow, ← mon_add, ← natCast_zsmul,
        ← natCast_zsmul, ← add_smul, show a + ((-a).toNat : ℤ) = a.toNat by omega]
  have mon_good (v : Index q) : good (mon v) := by
    rw [index_eq_sum_single v]
    generalize (univ : Finset (Fin q)) = s
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, show mon (0 : Index q) = 1 from rfl, ← e.map_one]
      exact image_good _
    | @insert i s hi ih =>
      rw [sum_insert hi, mon_add]
      exact mul_good (basis_good i _) ih
  change good P
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [← e.map_zero]; exact image_good _
  | add p r hp hr =>
    obtain ⟨f,d,hd,hf⟩ := hp
    obtain ⟨g,c,hc,hg⟩ := hr
    exact ⟨f*c + g*d,d*c,by rw [map_mul]; exact hd.mul hc,by
      rw [map_add,map_mul,map_mul,map_mul,hf,hg]; ring⟩
  | single v r =>
    have hr : e (r : R) * mon v = AddMonoidAlgebra.single v r := by
      rw [map_intCast, ← zsmul_eq_mul, mon, AddMonoidAlgebra.smul_single, zsmul_eq_mul,
        Int.cast_id, mul_one]
    rw [← hr]
    exact mul_good (image_good _) (mon_good _)

private theorem torus_eliminant {R F : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field F] (e : R[X] →+* Laurent (Index q))
    (h : ∀ i, mon (basisExp i) ∈ Set.range e)
    {P Q : Laurent (Index q)} (hp : P ≠ 0) (hq : Q ≠ 0) (hc : IsRelPrime P Q)
    (φ : Laurent (Index q) →+* F) (hP : φ P = 0) (hQ : φ Q = 0) :
    ∃ r : R, r ≠ 0 ∧ φ (e (C r)) = 0 := by
  obtain ⟨f,d,hd,hf⟩ := clear_monomials e h P
  obtain ⟨g,c,hc',hg⟩ := clear_monomials e h Q
  have hf0 : f ≠ 0 := fun hz => mul_ne_zero hp hd.ne_zero (hf.symm.trans (by rw [hz,map_zero]))
  have hg0 : g ≠ 0 := fun hz => mul_ne_zero hq hc'.ne_zero (hg.symm.trans (by rw [hz,map_zero]))
  obtain ⟨f',g',D,hfg,hf',hg'⟩ := UniqueFactorizationMonoid.exists_reduced_factors f hf0 g
  have hD : IsUnit (e D) := hc
    (hd.dvd_mul_right.mp (hf ▸ map_dvd e (show D ∣ f from ⟨f',hf'.symm⟩)))
    (hc'.dvd_mul_right.mp (hg ▸ map_dvd e (show D ∣ g from ⟨g',hg'.symm⟩)))
  obtain ⟨r,hr,A,B,hAB⟩ := coprime_eliminant
    (show f' ≠ 0 from fun h => hf0 (by rw [← hf',h,mul_zero]))
    (show g' ≠ 0 from fun h => hg0 (by rw [← hg',h,mul_zero])) hfg
  let ψ := φ.comp e
  have hne : ψ D ≠ 0 := (hD.map φ).ne_zero
  refine ⟨r,hr,?_⟩
  change ψ (C r) = 0
  have h1 : ψ (D * f') = 0 := by rw [hf', RingHom.comp_apply, hf, map_mul, hP, zero_mul]
  have h2 : ψ (D * g') = 0 := by rw [hg', RingHom.comp_apply, hg, map_mul, hQ, zero_mul]
  rw [map_mul] at h1 h2
  rw [hAB, map_add, map_mul, map_mul, (mul_eq_zero.mp h1).resolve_left hne,
    (mul_eq_zero.mp h2).resolve_left hne, mul_zero, mul_zero, add_zero]

/-- Projection of a common torus zero away from any one coordinate is
algebraically dependent. The eliminant has integral coefficients. -/
theorem dependent_projection {C₀ F : Type} [Field C₀] [CharZero C₀] [Field F] [Algebra C₀ F]
    {P Q : Laurent (Index q)} (hp : P ≠ 0) (hq : Q ≠ 0) (hc : IsRelPrime P Q)
    (φ : Laurent (Index q) →+* F) (hP : φ P = 0) (hQ : φ Q = 0) (i : Fin q) :
    ¬ AlgebraicIndependent C₀ (fun j : {j : Fin q // j ≠ i} => φ (torusVar j.1)) := by
  intro hi
  let ι := {j : Fin q // j ≠ i}
  let R := MvPolynomial ι ℤ
  let e₀ : R →+* Laurent (Index q) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) (fun j => mon (basisExp j.1))
  let e : R[X] →+* Laurent (Index q) := eval₂RingHom e₀ (mon (basisExp i))
  have hh (j : Fin q) : mon (basisExp j) ∈ Set.range e := by
    by_cases hj : j = i
    · exact ⟨X, by simp [hj, e]⟩
    · refine ⟨C (MvPolynomial.X (⟨j,hj⟩ : ι)), ?_⟩
      simp [e, e₀]
      exact MvPolynomial.eval₂Hom_X' (Int.castRingHom (Laurent (Index q)))
        (fun k : ι => mon (basisExp k.1)) ⟨j,hj⟩
  obtain ⟨r,hr,he⟩ := torus_eliminant e hh hp hq hc φ hP hQ
  let f : ι → F := fun j => φ (torusVar j.1)
  have hfi : AlgebraicIndependent ℤ f := hi.restrictScalars (algebraMap ℤ C₀).injective_int
  have hcomp : φ.comp (e.comp C) = (MvPolynomial.aeval f).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [e, e₀]
    · intro j
      simp only [RingHom.comp_apply, e, coe_eval₂RingHom, eval₂_C, e₀,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
      exact congrArg φ (MvPolynomial.eval₂Hom_X' (Int.castRingHom (Laurent (Index q)))
        (fun k : ι => mon (basisExp k.1)) j)
  apply hr
  apply hfi
  rw [map_zero]
  change (MvPolynomial.aeval f).toRingHom r = 0
  rw [← hcomp]
  exact he

end Elimination
end Manuscript.D26
