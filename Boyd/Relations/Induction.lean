module

public import Boyd.Relations.RankTwo
public import Boyd.LimitReduction

@[expose] public section

/-!
# Induction on the rank of the character lattice
-/

open scoped Polynomial
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- The uniformity assertion for positive-dimensional sections.
The exceptional characters must be uniform over sections and points. -/
def CommonCurveRelations : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ P Q : Laurent (Index q), P ≠ 0 → Q ≠ 0 → IsRelPrime P Q →
    ∃ S : Finset (Index q), (∀ v ∈ S, v ≠ 0) ∧
    ∀ (K : Type) [Field K] [NumberField K] (ξ : Kˣ) (a : Index q),
      ¬ IsOfFinOrder (ξ : K) →
      IntermediateField.adjoin ℚ ({(ξ : K)} : Set K) = ⊤ →
      (∀ d : ℤ, (∀ i : Fin q, d ∣ ofLex a i) → IsUnit d) →
      Set.InjOn (exponentHom a) P.coeff.support → Set.InjOn (exponentHom a) Q.coeff.support →
      evalMonomialSpecialization a ξ P = 0 → evalMonomialSpecialization a ξ Q = 0 →
      (¬ ∃ b : Index q, b ≠ 0 ∧ ∀ t : Kˣ,
        (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 ∧
        (∑ v ∈ Q.coeff.support, (Q.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0) →
      ∀ (e₁ e₂ : Index q) (α β : ℤ) (d : ℚ[X][X]),
        a = α • e₁ + β • e₂ → IsCoprime α β → 0 < gramDetZ e₁ e₂ →
        d ∣ planePolynomial P e₁ e₂ → d ∣ planePolynomial Q e₁ e₂ →
        (d.map (Polynomial.mapRingHom (algebraMap ℚ K))).evalEval
          ((ξ : K) ^ α) ((ξ : K) ^ β) = 0 →
        ∃ v ∈ S, exponentHom a v = 0

theorem finite_relations_of_common_curve_relations (hgeom : CommonCurveRelations) :
    FirstLimit.FiniteRelationBound := by
  classical
  change ∀ q : ℕ, ∀ P Q : Laurent (Index q), P ≠ 0 → Q ≠ 0 → IsRelPrime P Q → PairRelations P Q
  intro q
  induction q with
  | zero => exact fun P Q hp _ _ => pairRelations_zero P Q hp
  | succ m ih =>
    by_cases hm : 3 ≤ m + 1
    · intro P Q hp hq hc
      apply pairRelations_of_primitive (by omega) hp
      obtain ⟨S, hs, hsec⟩ := section_outside_translates hm ih hc
      obtain ⟨T, ht, hcurve⟩ := hgeom _ hm P Q hp hq hc
      refine ⟨S ∪ T, fun v hv => (Finset.mem_union.mp hv).elim (hs v) (ht v), ?_⟩
      intro K _ _ ξ a hnt hgen hprim hi hj hP hQ
      by_cases hex : ∃ v ∈ S, exponentHom a v = 0
      · obtain ⟨v, hv, he⟩ := hex
        exact ⟨v, Finset.mem_union_left _ hv, he⟩
      push Not at hex
      obtain ⟨hn, e₁, e₂, α, β, d, ha, hab, hg, hd, hd', hz⟩ :=
        hsec K ξ a hnt hgen hprim hi hj hP hQ hex
      obtain ⟨v, hv, he⟩ := hcurve K ξ a hnt hgen hprim hi hj hP hQ hn
        e₁ e₂ α β d ha hab hg hd hd' hz
      exact ⟨v, Finset.mem_union_right _ hv, he⟩
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · exact pairRelations_one
      · exact pairRelations_two

end Manuscript.D26
