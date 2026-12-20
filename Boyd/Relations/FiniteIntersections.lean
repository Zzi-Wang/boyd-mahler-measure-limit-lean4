module

public import Boyd.Relations.Resultants

@[expose] public section

open Polynomial Set
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

/-- The resultant bound yields a finite common zero set when both polynomials
have no common vertical component. -/
theorem finite_common_zeros_of_resultant {f g : ℂ[X][X]} {m n d₁ d₂ : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hf' : ∀ k, (f.coeff k).natDegree ≤ d₁) (hg' : ∀ k, (g.coeff k).natDegree ≤ d₂)
    (hres : polyResultant f g m n ≠ 0)
    (hvert : ∀ s : ℂ, f.map (evalRingHom s) ≠ 0 ∨ g.map (evalRingHom s) ≠ 0) :
    {p : ℂ × ℂ | (f.map (evalRingHom p.1)).eval p.2 = 0 ∧
      (g.map (evalRingHom p.1)).eval p.2 = 0}.Finite := by
  by_contra hinf
  obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (n * d₁ + m * d₂ + 1)
  have hle := common_roots_card_le hf hg hf' hg' hres hvert T (fun p hp => hT hp)
  omega

private theorem dependence_of_power_pair (z : ℂˣ) (a b : ℤ) :
    ∃ v : ℤ × ℤ, v ≠ 0 ∧ (z ^ a) ^ v.1 * (z ^ b) ^ v.2 = 1 := by
  by_cases hab : (a, b) = (0, 0)
  · have ha := congrArg Prod.fst hab
    refine ⟨(1, 0), by decide, ?_⟩
    change a = 0 at ha
    simp [ha]
  · refine ⟨(b, -a), ?_, ?_⟩
    · intro hv
      apply hab
      have hb := congrArg Prod.fst hv
      have ha := congrArg Prod.snd hv
      change b = 0 at hb
      change -a = 0 at ha
      exact Prod.ext (by omega) hb
    · rw [← zpow_mul, ← zpow_mul, ← zpow_add]
      have h : a * b + b * (-a) = 0 := by ring
      rw [h, zpow_zero]

/-- A finite common zero set in the two-dimensional torus gives finitely many
exceptional relations for non-torsion monomial specializations. -/
theorem finite_relations_of_finite_torus_points {T : Set (ℂˣ × ℂˣ)} (hT : T.Finite) :
    ∃ B : Finset (ℤ × ℤ), 0 ∉ B ∧
      ∀ (z : ℂˣ) (a b : ℤ), ¬ IsOfFinOrder z → (z ^ a, z ^ b) ∈ T →
        ∃ v ∈ B, a * v.1 + b * v.2 = 0 := by
  classical
  let B₀ := {p ∈ hT.toFinset | ∃ v : ℤ × ℤ, v ≠ 0 ∧ p.1 ^ v.1 * p.2 ^ v.2 = 1}
  have chooseRel (p : B₀) : ∃ v : ℤ × ℤ, v ≠ 0 ∧ p.val.1 ^ v.1 * p.val.2 ^ v.2 = 1 :=
    (Finset.mem_filter.mp p.property).2
  choose v hv hrel using chooseRel
  let B := B₀.attach.image v
  refine ⟨B, ?_, ?_⟩
  · intro hz
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hz
    exact hv p hp
  · intro z a b hz hp
    let p : B₀ := ⟨(z ^ a, z ^ b),
      Finset.mem_filter.mpr ⟨hT.mem_toFinset.mpr hp, dependence_of_power_pair z a b⟩⟩
    refine ⟨v p, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hr := hrel p
    change (z ^ a) ^ (v p).1 * (z ^ b) ^ (v p).2 = 1 at hr
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_zero z] at hr
    exact (injective_zpow_iff_not_isOfFinOrder.mpr hz) hr

/-- The finite-intersection case of the exceptional-relation bound for two
bivariate polynomial equations. -/
theorem finite_relations_for_bivariate_resultant {f g : ℂ[X][X]} {m n d₁ d₂ : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hf' : ∀ k, (f.coeff k).natDegree ≤ d₁) (hg' : ∀ k, (g.coeff k).natDegree ≤ d₂)
    (hres : polyResultant f g m n ≠ 0)
    (hvert : ∀ s : ℂ, f.map (evalRingHom s) ≠ 0 ∨ g.map (evalRingHom s) ≠ 0) :
    ∃ B : Finset (ℤ × ℤ), 0 ∉ B ∧
      ∀ (z : ℂˣ) (a b : ℤ), ¬ IsOfFinOrder z →
        (f.map (evalRingHom ((z ^ a : ℂˣ) : ℂ))).eval ((z ^ b : ℂˣ) : ℂ) = 0 →
        (g.map (evalRingHom ((z ^ a : ℂˣ) : ℂ))).eval ((z ^ b : ℂˣ) : ℂ) = 0 →
        ∃ v ∈ B, a * v.1 + b * v.2 = 0 := by
  let coePair (p : ℂˣ × ℂˣ) : ℂ × ℂ := (p.1, p.2)
  have hinj : Function.Injective coePair := fun p q h =>
    Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))
  have hfin := (finite_common_zeros_of_resultant hf hg hf' hg' hres hvert).preimage hinj.injOn
  obtain ⟨B, hB, hex⟩ := finite_relations_of_finite_torus_points hfin
  exact ⟨B, hB, fun z a b hz hfa hgb => hex z a b hz ⟨hfa, hgb⟩⟩

end Manuscript.D26
