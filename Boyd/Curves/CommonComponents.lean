module

public import Boyd.Curves.ConstantSlope
public import Boyd.Curves.FormalArcs
public import Boyd.Relations.Induction

@[expose] public section

/-!
# Uniform relations on common components
-/

open PowerSeries
open scoped Polynomial
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- At a generic point where the slope varies, its Taylor expansion has
a nonzero linear term. Thus the first jet survives passage to the limit. -/
private theorem section_arc_of_varying_slope {L : Type} [Field L] [CharZero L]
    (D : Derivation ℚ L L) (f : L →+* ℂ) {x y c : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdx : D x = x) (hdy : D y = y * c) (hdc : D c ≠ 0)
    {q : ℕ} {u w : Index q} (hu : u ≠ 0) {P Q : Laurent (Index q)}
    (hp : planePoint u w hx hy P = 0) (hq : planePoint u w hx hy Q = 0) :
    SectionArc P Q u w := by
  let φ := (differentialTaylor D f).comp (planePoint u w hx hy)
  refine ⟨hu,φ,differentialTaylor D f c,?_,?_,?_,?_⟩
  · rw [RingHom.comp_apply, hp, map_zero]
  · rw [RingHom.comp_apply, hq, map_zero]
  · rw [coeff_one_differentialTaylor]
    exact (map_ne_zero_iff f f.injective).mpr hdc
  · intro i
    rw [RingHom.comp_apply, planePoint_var, derivative_differentialTaylor,
      log_weight D hx hy hdx hdy]
    simp only [map_mul, map_add, map_intCast]

private theorem gram_left {q : ℕ} {u w : Index q} (hg : 0 < gramDetZ u w) :
    u ≠ 0 := by
  rintro rfl
  rw [gramDetZ, (normSqZ_eq_zero_iff (0 : Index q)).mpr rfl, zero_mul] at hg
  exact (not_lt_of_ge (sub_nonpos.mpr (sq_nonneg _))) hg

private theorem gram_right {q : ℕ} {u w : Index q} (hg : 0 < gramDetZ u w) :
    w ≠ 0 := by
  rintro rfl
  rw [gramDetZ, (normSqZ_eq_zero_iff (0 : Index q)).mpr rfl, mul_zero] at hg
  exact (not_lt_of_ge (sub_nonpos.mpr (sq_nonneg _))) hg

/-- A common component of a two-dimensional monomial section gives a
formal arc unless the given point lies on a common one-parameter translate. -/
theorem section_arc_of_component {q : ℕ} {P Q : Laurent (Index q)}
    {K : Type} [Field K] [Algebra ℚ K] (ξ : Kˣ) {a u w : Index q} {α β : ℤ}
    (ha : a = α • u + β • w) (hg : 0 < gramDetZ u w)
    {d : ℚ[X][X]} (hdP : d ∣ planePolynomial P u w) (hdQ : d ∣ planePolynomial Q u w)
    (hz : planeEval ((ξ : K)^α) ((ξ : K)^β) d = 0)
    (hn : ¬ ∃ b : Index q, b ≠ 0 ∧ ∀ t : Kˣ,
      (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 ∧
      (∑ v ∈ Q.coeff.support, (Q.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0) :
    SectionArc P Q u w := by
  obtain ⟨e,he,hez,hec⟩ := component_through_point d hz
  have heP := he.trans hdP
  have heQ := he.trans hdQ
  by_cases hv : e.natDegree = 0
  · exact (hn ⟨w,gram_right hg,fun t =>
      ⟨vertical_translate ha ξ hv hez heP t,vertical_translate ha ξ hv hez heQ t⟩⟩).elim
  obtain ⟨L,D,x,y,hx,hy,hdx,hker⟩ := generic_plane_point (hec.resolve_left hv) hv
    (zpow_ne_zero α ξ.ne_zero) (zpow_ne_zero β ξ.ne_zero) hez
  have hvan (R : Laurent (Index q)) : planePoint u w hx hy R = 0 ↔ e ∣ planePolynomial R u w :=
    (planePoint_zero_iff u w hx hy R).trans (hker _)
  have hP := (hvan P).mpr heP
  have hQ := (hvan Q).mpr heQ
  let c := D y / y
  have hdy : D y = y * c := (mul_div_cancel₀ (D y) hy).symm
  by_cases hdc : D c = 0
  · obtain ⟨b,hb,hweights⟩ := direction_of_constant_slope hg c
    have hspec (R : Laurent (Index q)) (hr : planePoint u w hx hy R = 0) :
        planePoint u w (zpow_ne_zero α ξ.ne_zero) (zpow_ne_zero β ξ.ne_zero) R = 0 := by
      rw [planePoint_zero_iff]
      obtain ⟨g,hg'⟩ := (hvan R).mp hr
      rw [hg',map_mul,hez,zero_mul]
    exact (hn ⟨b,hb,fun t =>
      ⟨translate_of_constant_slope D hx hy hdx hdy hdc ha ξ hweights hspec P hP t,
       translate_of_constant_slope D hx hy hdx hdy hdc ha ξ hweights hspec Q hQ t⟩⟩).elim
  · exact section_arc_of_varying_slope D L.val.toRingHom hx hy hdx hdy hdc (gram_left hg) hP hQ

/-- Uniform exceptional characters in the positive-dimensional case. -/
theorem common_curve_relations : CommonCurveRelations := by
  intro q hq P Q hp hQ hc
  obtain ⟨S,hS,hs⟩ := finite_relations_for_section_arcs (by omega) hp hQ hc
  refine ⟨S,hS,?_⟩
  intro K _ _ ξ a _ _ _ _ _ _ _ hn u w α β d ha _ hg hdP hdQ hz
  exact hs a u w (section_arc_of_component ξ ha hg hdP hdQ
    (by rw [planeEval_eq]; exact hz) hn) α β ha

/-- Bounded relations at common non-torsion zeros for the untranslated
monomial substitutions used in the first-limit-point theorem. -/
theorem finite_relation_bound : FirstLimit.FiniteRelationBound :=
  finite_relations_of_common_curve_relations common_curve_relations

end Manuscript.D26
