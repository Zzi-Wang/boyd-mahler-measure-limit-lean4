module

public import Boyd.Relations.FiniteIntersections
public import Boyd.Heights.DegreeBounds
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

open Finset Polynomial
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

private theorem injective_coprime_powers {K : Type*} [Field K]
    {a b : ℤ} (hab : IsCoprime a b) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : x ^ a = y ^ a) (hb : x ^ b = y ^ b) : x = y := by
  obtain ⟨u, v, huv⟩ := hab
  have h : a * u + b * v = 1 := by simpa only [mul_comm] using huv
  calc
    x = x ^ (a * u + b * v) := by rw [h, zpow_one]
    _ = (x ^ a) ^ u * (x ^ b) ^ v := by rw [zpow_add₀ hx, zpow_mul, zpow_mul]
    _ = (y ^ a) ^ u * (y ^ b) ^ v := by rw [ha, hb]
    _ = y ^ (a * u + b * v) := by rw [zpow_add₀ hy, zpow_mul, zpow_mul]
    _ = y := by rw [h, zpow_one]

private theorem algHom_eq_of_adjoin_eq_top {K : Type*} [Field K] [Algebra ℚ K]
    {x : K} (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤)
    {σ τ : K →ₐ[ℚ] ℂ} (h : σ x = τ x) : σ = τ := by
  ext y
  have hy : y ∈ IntermediateField.adjoin ℚ ({x} : Set K) := by rw [hx]; trivial
  exact IntermediateField.adjoin_induction (F := ℚ) (s := ({x} : Set K))
    (motive := fun z _ => σ z = τ z)
    (fun z hz => Set.mem_singleton_iff.mp hz ▸ h)
    (fun z => (σ.commutes z).trans (τ.commutes z).symm)
    (fun z w _ _ hz hw => by rw [map_add, map_add, hz, hw])
    (fun z _ hz => by rw [map_inv₀, map_inv₀, hz])
    (fun z w _ _ hz hw => by rw [map_mul, map_mul, hz, hw])
    hy

/-- The degree comparison for the two-dimensional intersection in the
untranslated case. Rational equations contain every conjugate, and coprime
exponents make the conjugate points distinct. -/
theorem finrank_le_bivariate_bezout {K : Type} [Field K] [NumberField K]
    {ξ : K} (hξ : ξ ≠ 0) (hgen : IntermediateField.adjoin ℚ ({ξ} : Set K) = ⊤)
    {a b : ℤ} (hab : IsCoprime a b) (f g : ℚ[X][X])
    (hf : (f.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ a) (ξ ^ b) = 0)
    (hg : (g.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ a) (ξ ^ b) = 0)
    (m n d₁ d₂ : ℕ) :
    let fC := f.map (mapRingHom (algebraMap ℚ ℂ))
    let gC := g.map (mapRingHom (algebraMap ℚ ℂ))
    fC.natDegree ≤ m → gC.natDegree ≤ n →
    (∀ k, (fC.coeff k).natDegree ≤ d₁) → (∀ k, (gC.coeff k).natDegree ≤ d₂) →
    polyResultant fC gC m n ≠ 0 →
    (∀ x : ℂ, fC.map (evalRingHom x) ≠ 0 ∨ gC.map (evalRingHom x) ≠ 0) →
    Module.finrank ℚ K ≤ n * d₁ + m * d₂ := by
  classical
  intro fC gC hfm hgn hfc hgc hres hvert
  let point (σ : K →ₐ[ℚ] ℂ) : ℂ × ℂ := (σ ξ ^ a, σ ξ ^ b)
  have hpoint : Function.Injective point := by
    intro σ τ heq
    apply algHom_eq_of_adjoin_eq_top hgen
    exact injective_coprime_powers hab ((map_ne_zero_iff σ σ.injective).mpr hξ)
      ((map_ne_zero_iff τ τ.injective).mpr hξ)
      (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have mapPoint (p : ℚ[X][X])
      (hp : (p.map (mapRingHom (algebraMap ℚ K))).evalEval (ξ ^ a) (ξ ^ b) = 0)
      (σ : K →ₐ[ℚ] ℂ) :
      (p.map (mapRingHom (algebraMap ℚ ℂ))).evalEval (point σ).1 (point σ).2 = 0 := by
    have he : σ.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ :=
      RingHom.ext σ.commutes
    have h := map_mapRingHom_evalEval σ.toRingHom
      (p.map (mapRingHom (algebraMap ℚ K))) (ξ ^ a) (ξ ^ b)
    rw [hp, map_zero, Polynomial.map_map, Polynomial.mapRingHom_comp, he] at h
    change (p.map (mapRingHom (algebraMap ℚ ℂ))).evalEval
      (σ (ξ ^ a)) (σ (ξ ^ b)) = 0 at h
    simpa only [point, map_zpow₀ σ] using h
  let S : Finset (ℂ × ℂ) := Finset.univ.map ⟨point, hpoint⟩
  have hS (p : ℂ × ℂ) (hp : p ∈ S) :
      (fC.map (evalRingHom p.1)).eval p.2 = 0 ∧ (gC.map (evalRingHom p.1)).eval p.2 = 0 := by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hp
    rw [map_evalRingHom_eval, map_evalRingHom_eval]
    exact ⟨mapPoint f hf σ, mapPoint g hg σ⟩
  have hc : S.card = Module.finrank ℚ K := by
    rw [Finset.card_map, Finset.card_univ, AlgHom.card ℚ K ℂ]
  rw [← hc]
  exact common_roots_card_le hfm hgn hfc hgc hres hvert S hS

end Manuscript.D26
