module

public import Boyd.Relations.MonomialDirections
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.Real.Hyperreal

@[expose] public section

/-!
# From sequences of sections to finite exceptional sets
-/

open Filter

noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- A finite exhaustion of the nonzero characters of the torus. -/
def characterBox (q n : ℕ) : Finset (Index q) := by
  classical
  let A := Fin q → Set.Icc (-(n : ℤ)) (n : ℤ)
  exact (Finset.univ.image (fun x : A => toLex (fun i => (x i).val))).erase 0

theorem mem_characterBox {q n : ℕ} {v : Index q} (hv : v ≠ 0) (hn : maxAbs v ≤ n) :
    v ∈ characterBox q n := by
  classical
  have hi (i : Fin q) : |ofLex v i| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun j => (ofLex v j).natAbs)
      (Finset.mem_univ i)).trans hn
  exact Finset.mem_erase.mpr ⟨hv, Finset.mem_image.mpr
    ⟨fun i => ⟨ofLex v i, abs_le.mp (hi i)⟩, Finset.mem_univ _, rfl⟩⟩

/-- An integral relation holding on an ultrafilter-large set in every sequence
of sections gives a finite list independent of the section. -/
theorem finite_relations_of_sequence {q : ℕ} (bad : Index q → Prop)
    (hseq : ∀ a : ℕ → Index q, (∀ n, bad (a n)) →
      ∃ v : Index q, v ≠ 0 ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), exponentHom (a n) v = 0) :
    ∃ S : Finset (Index q), (∀ v ∈ S, v ≠ 0) ∧
      ∀ a, bad a → ∃ v ∈ S, exponentHom a v = 0 := by
  classical
  by_contra! h
  have hex (n : ℕ) := h (characterBox q n) (fun _ hv => (Finset.mem_erase.mp hv).1)
  choose a ha hav using hex
  obtain ⟨v, hv, he⟩ := hseq a ha
  obtain ⟨n, hn, hzero⟩ := (((eventually_ge_atTop (maxAbs v)).filter_mono
    Nat.hyperfilter_le_atTop).and he).exists
  exact hav n v (mem_characterBox hv hn) hzero

theorem finite_relations_of_plane_sequence {q : ℕ}
    (bad : Index q → Index q → Index q → Prop)
    (hseq : ∀ a u w : ℕ → Index q, (∀ n, bad (a n) (u n) (w n)) →
      ∃ v : Index q, v ≠ 0 ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        dotZ v (u n) = 0 ∧ dotZ v (w n) = 0) :
    ∃ S : Finset (Index q), (∀ v ∈ S, v ≠ 0) ∧
      ∀ a u w, bad a u w → ∀ α β : ℤ, a = α • u + β • w →
      ∃ v ∈ S, exponentHom a v = 0 := by
  classical
  let occurs (a : Index q) := ∃ u w, bad a u w ∧ ∃ α β : ℤ, a = α • u + β • w
  have h (a : ℕ → Index q) (ha : ∀ n, occurs (a n)) :
      ∃ v : Index q, v ≠ 0 ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), exponentHom (a n) v = 0 := by
    choose u w hb α β he using ha
    obtain ⟨v, hv, hz⟩ := hseq a u w hb
    refine ⟨v, hv, ?_⟩
    filter_upwards [hz] with n hn
    have symm (x : Index q) : exponentHom x v = exponentHom v x := by
      change dotZ v x = dotZ x v
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [symm, he, map_add, map_zsmul, map_zsmul, ← symm, ← symm,
      show exponentHom (u n) v = 0 from hn.1, show exponentHom (w n) v = 0 from hn.2,
      smul_zero, smul_zero, zero_add]
  obtain ⟨S, hs, hr⟩ := finite_relations_of_sequence occurs h
  exact ⟨S, hs, fun a u w hb α β he => hr a ⟨u, w, hb, α, β, he⟩⟩

/-- The coefficient field used for a sequence of two-dimensional sections. -/
abbrev SectionField := Filter.Germ (hyperfilter ℕ : Filter ℕ) ℂ

def weightSequence {q : ℕ} (u : ℕ → Index q) (i : Fin q) : SectionField :=
  ↑(fun n => (ofLex (u n) i : ℂ))

private def sectionMap : (ℕ → ℂ) →+* SectionField where
  toFun f := ↑f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem weight_relation_transfer {q : ℕ} (u : ℕ → Index q) (v : Index q)
    (h : ∑ i : Fin q, (ofLex v i : SectionField) * weightSequence u i = 0) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), dotZ v (u n) = 0 := by
  have he : sectionMap (fun n => (dotZ v (u n) : ℂ)) = 0 := by
    have hsum : (fun n => (dotZ v (u n) : ℂ)) =
        ∑ i : Fin q, (ofLex v i : ℕ → ℂ) * (fun n => (ofLex (u n) i : ℂ)) := by
      funext n
      simp only [dotZ, Int.cast_sum, Int.cast_mul, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply]
    rw [hsum, map_sum]
    simp only [map_mul, map_intCast]
    exact h
  have hzero : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (dotZ v (u n) : ℂ) = 0 :=
    Filter.Germ.coe_eq.mp (show (↑(fun n => (dotZ v (u n) : ℂ)) : SectionField) =
      ↑(fun _ : ℕ => (0 : ℂ)) from he)
  exact hzero.mono fun _ hn => Int.cast_eq_zero.mp hn

end Manuscript.D26
