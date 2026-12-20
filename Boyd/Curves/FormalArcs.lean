module

public import Boyd.Curves.TranscendenceDegree
public import Boyd.Differential.Taylor
public import Boyd.Relations.Uniformity

@[expose] public section

/-!
# Simultaneous relations from formal arcs
-/

open Filter PowerSeries
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- A common formal arc parameterized so the first logarithmic derivative
is 1 and the second has nonzero linear coefficient. -/
def SectionArc {q : ℕ} (P Q : Laurent (Index q)) (u w : Index q) : Prop :=
  u ≠ 0 ∧ ∃ (φ : Laurent (Index q) →+* PowerSeries ℂ) (c : PowerSeries ℂ),
    φ P = 0 ∧ φ Q = 0 ∧ coeff 1 c ≠ 0 ∧
      ∀ i : Fin q, derivative (φ (torusVar i)) =
        φ (torusVar i) * ((ofLex u i : PowerSeries ℂ) + (ofLex w i : PowerSeries ℂ) * c)

private theorem weightSequence_nonzero {q : ℕ} (u : ℕ → Index q) (hu : ∀ n, u n ≠ 0) :
    ∃ i, weightSequence u i ≠ 0 := by
  by_contra! hn
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, ofLex (u n) i = 0 := by
    rw [eventually_all]
    intro i
    have hz : seqToHyperComplex (fun n => (ofLex (u n) i : ℂ)) = 0 := hn i
    exact (seqToHyperComplex_eq_zero_iff _).mp hz |>.mono fun _ h => Int.cast_eq_zero.mp h
  obtain ⟨n,h⟩ := he.exists
  exact hu n (ofLex.injective (funext h))

private theorem constant_sequence {q : ℕ} (u : ℕ → Index q) (i : Fin q) :
    seqToPowerSeriesHyper (fun n => (ofLex (u n) i : PowerSeries ℂ)) =
      C (weightSequence u i) := by
  have h := seqToPowerSeriesHyper_const (fun n => (ofLex (u n) i : ℂ))
  simp only [map_intCast] at h
  exact h

private theorem independent_at_first_order {k : Type} [Field k]
    (c : PowerSeries k) (hc : coeff 1 c ≠ 0) (a b : k) :
    C a + C b * c = 0 → a = 0 ∧ b = 0 := by
  intro he
  have h := congrArg (coeff 1) he
  simp only [map_add, coeff_C, one_ne_zero, ↓reduceIte, coeff_C_mul, zero_add, map_zero] at h
  have hb : b = 0 := (mul_eq_zero.mp h).resolve_right hc
  simp only [hb, map_zero, zero_mul, add_zero] at he
  exact ⟨C_injective (he.trans (map_zero _).symm),hb⟩

set_option maxHeartbeats 500000 in
/-- A differential relation in the fraction field of the power series
forces a simultaneous integral relation on both columns of the section. -/
private theorem arc_ax_relation {k : Type} [Field k] [CharZero k] {q : ℕ} (hq : 1 ≤ q)
    {P Q : Laurent (Index q)} (hp : P ≠ 0) (hq' : Q ≠ 0) (hc : IsRelPrime P Q)
    (u w : Fin q → k) (hu : ∃ i, u i ≠ 0)
    (φ : Laurent (Index q) →+* PowerSeries k) (c : PowerSeries k)
    (hP : φ P = 0) (hQ : φ Q = 0) (h1 : coeff 1 c ≠ 0)
    (hδ : ∀ i : Fin q, derivative (φ (torusVar i)) =
      φ (torusVar i) * (C (u i) + C (w i) * c)) :
    ∃ v : Index q, v ≠ 0 ∧
      (∑ i : Fin q, (ofLex v i : k) * u i) = 0 ∧
      (∑ i : Fin q, (ofLex v i : k) * w i) = 0 := by
  let F := FractionRing (PowerSeries k)
  let j : PowerSeries k →+* F := algebraMap _ _
  let ι : k →+* F := algebraMap k F
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hjC (a : k) : j (C a) = ι a :=
    (IsScalarTower.algebraMap_apply k (PowerSeries k) F _).symm
  have hind (a b : k) (h : ι a * 1 + ι b * j c = 0) : a = 0 ∧ b = 0 := by
    apply independent_at_first_order c h1 a b
    apply hj
    rw [map_add, map_mul, hjC, hjC, map_zero]
    rwa [mul_one] at h
  let D := psFracDeriv k
  let ψ := j.comp φ
  let x : Fin q → Fˣ := fun i => ((torusVar_unit i).map ψ).unit
  let y : Fin q → F := fun i =>
    ι (u i) * j X + ι (w i) * j (seriesPrimitive c)
  have hDj (p : PowerSeries k) : D (j p) = j (derivative p) := by
    dsimp only [D, psFracDeriv, j, F]
    rw [quotientDeriv_algebraMap]
  have hy (i : Fin q) : D (y i) = ι (u i) * 1 + ι (w i) * j c := by
    dsimp only [y]
    rw [D.map_add, D.leibniz, D.leibniz, hDj, hDj, ← hjC, ← hjC, hDj, hDj, derivative_C, derivative_C, map_zero,
      derivative_X, derivative_seriesPrimitive, map_one, smul_zero, smul_zero, add_zero, add_zero,
      smul_eq_mul, smul_eq_mul]
  have hx (i : Fin q) : D (x i : F) = (x i : F) * D (y i) := by
    change D (j (φ (torusVar i))) = j (φ (torusVar i)) * _
    rw [hDj, hδ, map_mul, map_add, map_mul, hjC, hjC, hy, mul_one]
  have hn : ∃ i, D (y i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hu
    exact ⟨i,fun h => hi (hind _ _ ((hy i).symm.trans h)).1⟩
  have ht := trdeg_le_of_vanish_coprime (C := k) hq hp hq' hc ψ y (j X) (j (seriesPrimitive c))
    u w
    (by rw [RingHom.comp_apply,hP,map_zero]) (by rw [RingHom.comp_apply,hQ,map_zero]) (fun _ => rfl)
  obtain ⟨v,hv,hr⟩ := ax_theorem_powerSeries (C := k) hq x y hx hn ht
  refine ⟨v,hv,hind _ _ ?_⟩
  change ∑ i : Fin q, (ofLex v i : F) * D (y i) = 0 at hr
  simp only [hy, mul_add, Finset.sum_add_distrib, mul_one] at hr
  simp only [map_sum, map_mul, map_intCast, Finset.sum_mul, mul_assoc, mul_one]
  exact hr

theorem section_arc_sequence {q : ℕ} (hq : 1 ≤ q)
    {P Q : Laurent (Index q)} (hp : P ≠ 0) (hq' : Q ≠ 0) (hc : IsRelPrime P Q)
    (u w : ℕ → Index q) (ha : ∀ n, SectionArc P Q (u n) (w n)) :
    ∃ v : Index q, v ≠ 0 ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      dotZ v (u n) = 0 ∧ dotZ v (w n) = 0 := by
  choose φ c hP hQ h1 hδ using fun n => (ha n).2
  let ψ := seriesLimit.comp (RingHom.pi φ)
  have he (R) : ψ R = seqToPowerSeriesHyper (fun n => φ n R) := rfl
  have hz (R : Laurent (Index q)) (h : ∀ n, φ n R = 0) : ψ R = 0 := by
    change seriesLimit (fun n => φ n R) = 0
    rw [show (fun n => φ n R) = 0 from funext h, map_zero]
  have hc1 : coeff 1 (seqToPowerSeriesHyper c) ≠ 0 := by
    rw [coeff_seqToPowerSeriesHyper]
    exact seqToHyperComplex_ne_zero_of_forall h1
  have hder (i : Fin q) : derivative (ψ (torusVar i)) =
      ψ (torusVar i) * (C (weightSequence u i) + C (weightSequence w i) * seqToPowerSeriesHyper c) := by
    rw [he, seqToPowerSeriesHyper_derivative]
    simp only [hδ, seqToPowerSeriesHyper_mul, seqToPowerSeriesHyper_add, constant_sequence]
  obtain ⟨v,hv,hv₁,hv₂⟩ := arc_ax_relation (k := HyperComplex) hq hp hq' hc
    (weightSequence u) (weightSequence w) (weightSequence_nonzero u fun n => (ha n).1)
    ψ _ (hz P hP) (hz Q hQ) hc1 hder
  exact ⟨v,hv,(weight_relation_transfer u v hv₁).and (weight_relation_transfer w v hv₂)⟩

/-- The relation set is chosen before the plane or the exponent vector. -/
theorem finite_relations_for_section_arcs {q : ℕ} (hq : 1 ≤ q)
    {P Q : Laurent (Index q)} (hp : P ≠ 0) (hq' : Q ≠ 0) (hc : IsRelPrime P Q) :
    ∃ S : Finset (Index q), (∀ v ∈ S, v ≠ 0) ∧
      ∀ a u w, SectionArc P Q u w → ∀ α β : ℤ, a = α • u + β • w →
      ∃ v ∈ S, exponentHom a v = 0 :=
  finite_relations_of_plane_sequence (fun _ u w => SectionArc P Q u w)
    (fun _ u w ha => section_arc_sequence hq hp hq' hc u w ha)

end Manuscript.D26
