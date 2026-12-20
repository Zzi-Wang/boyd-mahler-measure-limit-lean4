module

public import Boyd.Relations.PlaneRestriction
public import Boyd.LowerBound.NewtonGeometry

@[expose] public section

open Finset

noncomputable section
namespace Manuscript.D26

open Manuscript.D23

/-- Every additive map to the univariate exponent lattice comes from a weight. -/
theorem exists_exponentHom {q : ℕ} (ψ : Index q →+ ℤ) :
    ∃ a : Index q, exponentHom a = ψ := by
  let a : Index q := toLex fun i => ψ (toLex (Pi.single i 1))
  refine ⟨a, ?_⟩
  ext v
  rw [index_eq_sum_single v]
  simp only [map_sum, map_zsmul, exponentHom_of_basis]
  rfl

/-- In dimension at least two, a bounded family of weights has a finite family
of nonzero perpendicular characters. -/
theorem finite_perpendicular_relations {q : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    ∃ B : Finset (Index q), (∀ v ∈ B, v ≠ 0) ∧
      ∀ a : Index q, maxAbs a ≤ N → ∃ v ∈ B, exponentHom a v = 0 := by
  classical
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have he : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let e (i : Fin q) : Index q := toLex (Pi.single i 1)
  have coord (i : Fin q) (x : Index q) :
      exponentHom x (e i) = ofLex x i := exponentHom_of_basis x i
  have hperp (a : Index q) : ∃ v : Index q, v ≠ 0 ∧ exponentHom a v = 0 := by
    by_cases h0 : ofLex a i = 0
    · refine ⟨e i, ?_, (coord i a).trans h0⟩
      intro hz
      have h := congrArg (fun x : Index q => ofLex x i) hz
      have hi : (Pi.single i (1 : ℤ) : Fin q → ℤ) i = 0 := h
      simp at hi
    · refine ⟨ofLex a j • e i + (-ofLex a i) • e j, ?_, ?_⟩
      · intro hz
        have h := congrArg (fun x : Index q => ofLex x j) hz
        change ofLex a j * (Pi.single i (1 : ℤ) : Fin q → ℤ) j +
          (-ofLex a i) * (Pi.single j (1 : ℤ) : Fin q → ℤ) j = 0 at h
        apply h0
        simpa [Pi.single_eq_of_ne hij.symm] using h
      · rw [map_add, map_zsmul, map_zsmul, coord i a, coord j a]
        change ofLex a j * ofLex a i + (-ofLex a i) * ofLex a j = 0
        ring
  let A := Fin q → Set.Icc (-(N : ℤ)) (N : ℤ)
  let a (x : A) : Index q := toLex fun k => (x k).val
  choose v hv hvperp using fun x : A => hperp (a x)
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hv x
  · intro u hu
    have hr (k : Fin q) : |ofLex u k| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Finset.le_sup (f := fun k : Fin q => (ofLex u k).natAbs)
        (Finset.mem_univ k)).trans hu
    let x : A := fun k => ⟨ofLex u k, abs_le.mp (hr k)⟩
    exact ⟨v x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hvperp x⟩

/-- Divide a nonzero weight by its content by taking a power of the parameter. -/
theorem primitive_monomial_direction {q : ℕ} {a : Index q} (ha : a ≠ 0) :
    ∃ (d : ℤ) (a₀ : Index q), 0 < d ∧ a = d • a₀ ∧
      ∀ c : ℤ, (∀ i : Fin q, c ∣ ofLex a₀ i) → IsUnit c := by
  have h : ofLex a ≠ 0 := fun hz => ha (ofLex.injective hz)
  obtain ⟨d, w, hd, ⟨u, hu⟩, hw⟩ := FirstLimit.make_primitive h
  refine ⟨d, toLex w, hd, ?_, ?_⟩
  · exact ofLex.injective (funext hw)
  · intro c hc
    apply isUnit_iff_dvd_one.mpr
    rw [← hu]
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (hc i) _)

end Manuscript.D26
