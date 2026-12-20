module

public import Boyd.Curves.Elimination
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Analysis.Complex.Cardinality

@[expose] public section

/-!
# A differential field at a generic point of a plane curve
-/

open Polynomial
open scoped Polynomial
noncomputable section
namespace Manuscript.D26

/-- Evaluation of a rational plane equation, first in the inner variable. -/
def planeEval {K : Type} [Field K] [Algebra ℚ K] (x y : K) : ℚ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (algebraMap ℚ K) x) y

theorem planeEval_eq {K : Type} [Field K] [Algebra ℚ K] (x y : K) (p : ℚ[X][X]) :
    planeEval x y p = (p.map (mapRingHom (algebraMap ℚ K))).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

private theorem exists_transcendental_complex : ∃ x : ℂ, Transcendental ℚ x := by
  by_contra hn
  apply not_countable_complex
  apply (Algebraic.countable ℚ ℂ).mono
  exact fun x _ => by_contra fun h => hn ⟨x,h⟩

/-- An irreducible plane equation through a generic abscissa generates
the entire kernel of evaluation. -/
private theorem generic_kernel {d : ℚ[X][X]} (hd : Irreducible d)
    {x y : ℂ} (hx : Transcendental ℚ x) (hz : planeEval x y d = 0)
    (p : ℚ[X][X]) : planeEval x y p = 0 ↔ d ∣ p := by
  constructor
  · intro hp
    by_contra h
    have hp0 : p ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    obtain ⟨r,hr,A,B,hAB⟩ := coprime_eliminant hd.ne_zero hp0
      (hd.isRelPrime_iff_not_dvd.mpr h)
    have h0 : planeEval x y (C r) = 0 := by
      rw [hAB,map_add,map_mul,map_mul,hz,hp,mul_zero,mul_zero,zero_add]
    exact hx ⟨r,hr,by simpa only [planeEval,coe_eval₂RingHom,eval₂_C,aeval_def] using h0⟩
  · rintro ⟨g,rfl⟩
    rw [map_mul,hz,zero_mul]

private theorem differential_extension {k : Type} [Field k] [Algebra k ℂ] {x y : ℂ} (hx : Transcendental k x)
    (hy : IsAlgebraic (IntermediateField.adjoin k ({x} : Set ℂ)) y) :
    ∃ (L : IntermediateField k ℂ) (D : Derivation k L L) (a b : L),
      (a : ℂ) = x ∧ (b : ℂ) = y ∧ D a = a := by
  let t : Unit → ℂ := fun _ => x
  have ht : AlgebraicIndependent k t := (algebraicIndependent_singleton_iff ()).mpr hx
  let E := IntermediateField.adjoin k (Set.range t)
  let a : E := ⟨x,IntermediateField.subset_adjoin k _ ⟨(),rfl⟩⟩
  let e := fractionRingAdjoinEquiv t ht
  let δ := derivTransfer e (mvFracDeriv k ())
  have hδ : δ a = 1 := by
    have he : e.symm a = algebraMap (MvPolynomial Unit k) _ (MvPolynomial.X ()) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact Subtype.ext (fractionRingAdjoinEquiv_X t ht ()).symm
    change e (mvFracDeriv k () (e.symm a)) = 1
    rw [he, mvFracDeriv_X, ite_eq_left rfl, map_one]
  have hy' : IsAlgebraic E y := by
    have he : E = IntermediateField.adjoin k ({x} : Set ℂ) :=
      congrArg (IntermediateField.adjoin k) (show Set.range t = {x} by ext z; simp [t])
    exact (congrArg (fun T : IntermediateField k ℂ => IsAlgebraic T y) he).mpr hy
  let L := E ⊔ IntermediateField.adjoin k ({y} : Set ℂ)
  let D := adjoinOneDeriv E (a • δ) hy'
  refine ⟨L,D.1,⟨a.1,(le_sup_left : E ≤ L) a.2⟩,
    ⟨y,(le_sup_right : IntermediateField.adjoin k ({y} : Set ℂ) ≤ L) (IntermediateField.mem_adjoin_simple_self k y)⟩,rfl,rfl,?_⟩
  apply Subtype.ext
  refine (D.2 a).trans ?_
  rw [smul_apply, hδ, smul_eq_mul, mul_one]

/-- A nonvertical irreducible component through a torus point can be
studied in a subfield of the complex numbers with a derivation D x = x. -/
theorem generic_plane_point {K : Type} [Field K] [Algebra ℚ K]
    {d : ℚ[X][X]} (hd : Irreducible d) (hdeg : d.natDegree ≠ 0)
    {x₀ y₀ : K} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (hz₀ : planeEval x₀ y₀ d = 0) :
    ∃ (L : IntermediateField ℚ ℂ) (D : Derivation ℚ L L) (a b : L),
      a ≠ 0 ∧ b ≠ 0 ∧ D a = a ∧ ∀ p : ℚ[X][X], planeEval a b p = 0 ↔ d ∣ p := by
  obtain ⟨x,hx⟩ := exists_transcendental_complex
  let e : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) x
  have he : Function.Injective e := transcendental_iff_injective.mp hx
  have hnd : (d.map e).natDegree ≠ 0 := by
    rwa [natDegree_map_eq_of_injective he]
  have hdeg' : (d.map e).degree ≠ 0 := by
    intro h
    exact hnd (by rw [natDegree, h]; rfl)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root (d.map e) hdeg'
  have hz : planeEval x y d = 0 := by rw [IsRoot.def,eval_map] at hy; exact hy
  let E := IntermediateField.adjoin ℚ ({x} : Set ℂ)
  let x' : E := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let e' : ℚ[X] →+* E := eval₂RingHom (algebraMap ℚ E) x'
  have he' : (algebraMap E ℂ).comp e' = e := by
    ext <;> simp [e, e', x']
  have hi : Function.Injective e' := fun _ _ h => he (by
    rw [← he',RingHom.comp_apply,RingHom.comp_apply,h])
  have hyalg : IsAlgebraic E y := by
    refine ⟨d.map e', (Polynomial.map_ne_zero_iff hi).mpr hd.ne_zero, ?_⟩
    rw [aeval_def, eval₂_map, he']
    exact hz
  obtain ⟨L,D,a,b,ha,hb,hD⟩ := differential_extension hx hyalg
  have hφ : L.val.toRingHom.comp (planeEval a b) = planeEval x y := by
    ext <;> simp [planeEval, ha, hb]
  have hker (p : ℚ[X][X]) : planeEval a b p = 0 ↔ d ∣ p := by
    rw [← generic_kernel hd hx hz p, ← hφ, RingHom.comp_apply,
      map_eq_zero_iff _ L.val.injective]
  have hpt (p : ℚ[X][X]) (hp : planeEval a b p = 0) : planeEval x₀ y₀ p = 0 := by
    obtain ⟨f,rfl⟩ := (hker p).mp hp
    rw [map_mul,hz₀,zero_mul]
  refine ⟨L,D,a,b,?_,?_,hD,hker⟩
  · intro h
    exact hx₀ (by simpa [planeEval] using hpt (C X) (by simp [planeEval, h]))
  · intro h
    exact hy₀ (by simpa [planeEval] using hpt X (by simp [planeEval, h]))

/-- Keep a single irreducible component through the prescribed point.
The identically zero equation is included in the vertical case. -/
theorem component_through_point {K : Type} [Field K] [Algebra ℚ K]
    (d : ℚ[X][X]) {x y : K} (hz : planeEval x y d = 0) :
    ∃ e, e ∣ d ∧ planeEval x y e = 0 ∧ (e.natDegree = 0 ∨ Irreducible e) := by
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ⟨0,dvd_refl _,hz,Or.inl natDegree_zero⟩
  | unit u hu => exact ((hu.map (planeEval x y)).ne_zero hz).elim
  | mul a i _ hi ih =>
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact ⟨i,dvd_mul_right _ _,h,Or.inr hi⟩
    · obtain ⟨e,hd,he,hc⟩ := ih h
      exact ⟨e,dvd_mul_of_dvd_right hd _,he,hc⟩

end Manuscript.D26
