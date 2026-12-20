module

public import Boyd.Curves.Elimination
public import Boyd.Differential.Ax

@[expose] public section

/-!
# A transcendence degree bound for torus sections
-/

noncomputable section
namespace Manuscript.D26
open Manuscript.D23
open scoped Cardinal

/-- A generating family has a subfamily of algebraically independent
elements of size the transcendence degree. -/
private theorem generators_basis {C F ι : Type} [Field C] [Field F] [Algebra C F]
    (g : ι → F) :
    ∃ (B : Type) (l : B → ι), Function.Injective l ∧ AlgebraicIndependent C (g ∘ l) ∧
      #B = Algebra.trdeg C (IntermediateField.adjoin C (Set.range g)) := by
  classical
  let K := IntermediateField.adjoin C (Set.range g)
  let G : ι → K := fun i => ⟨g i, IntermediateField.subset_adjoin C _ ⟨i,rfl⟩⟩
  have htop : IntermediateField.adjoin C (Set.range G) = ⊤ := by
    apply K.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range G)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop]
    exact ⟨fun a => ⟨Polynomial.X - Polynomial.C ⟨a, trivial⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩⟩
  obtain ⟨b,hb,hind⟩ := exists_isTranscendenceBasis_subset (R := C) (Set.range G)
  choose l hl using fun i : b => hb i.property
  have hil : Function.Injective l := fun i j hij => Subtype.ext (by rw [← hl, ← hl, hij])
  refine ⟨b,l,hil,?_,hind.cardinalMk_eq_trdeg⟩
  have he : g ∘ l = K.val ∘ (Subtype.val : b → K) := by
    funext i
    exact congrArg K.val (hl i)
  rw [he]
  exact hind.1.map K.val.injective.injOn

/-- Among more than q elements of a family of q+2 generators,
all but at most one of the first q generators occur. -/
private theorem projection_in_range {q : ℕ} (hq : 1 ≤ q)
    {B : Type} [Fintype B] (l : B → Fin q ⊕ Bool) (hl : Function.Injective l)
    (hcard : q < Fintype.card B) :
    ∃ i : Fin q, ∀ j : {j : Fin q // j ≠ i}, ∃ b, l b = Sum.inl j.1 := by
  classical
  let s := Finset.univ.image l
  have hs : sᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
      show s.card = Fintype.card B by rw [Finset.card_image_of_injective _ hl, Finset.card_univ]]
    omega
  by_cases hm : ∃ i, Sum.inl i ∉ s
  · obtain ⟨i,hi⟩ := hm
    refine ⟨i,fun j => ?_⟩
    have hj : Sum.inl j.1 ∈ s := by
      by_contra hj
      exact j.2 (Sum.inl.inj (Finset.card_le_one_iff.mp hs
        (Finset.mem_compl.mpr hj) (Finset.mem_compl.mpr hi)))
    simpa only [s, Finset.mem_image, Finset.mem_univ, true_and] using hj
  · push Not at hm
    refine ⟨⟨0,hq⟩,fun j => ?_⟩
    simpa only [s, Finset.mem_image, Finset.mem_univ, true_and] using hm j.1

/-- Two coprime equations cost two degrees of freedom. The logarithms
in a two-dimensional section add at most two more. -/
theorem trdeg_le_of_vanish_coprime {C F : Type} [Field C] [CharZero C] [Field F] [Algebra C F]
    {q : ℕ} (hq : 1 ≤ q) {P Q : Laurent (Index q)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsRelPrime P Q)
    (φ : Laurent (Index q) →+* F) (y : Fin q → F) (u w : F) (c₁ c₂ : Fin q → C)
    (hPx : φ P = 0) (hQx : φ Q = 0)
    (hy : ∀ j : Fin q, y j = algebraMap C F (c₁ j) * u + algebraMap C F (c₂ j) * w) :
    ∀ (m : ℕ) (z : Fin m → ↥(IntermediateField.adjoin C
      (Set.range (fun j => φ (torusVar j)) ∪ Set.range y))),
      AlgebraicIndependent C z → m ≤ q := by
  classical
  let g : Fin q ⊕ Bool → F := Sum.elim (fun j => φ (torusVar j)) (fun b => if b then w else u)
  let K := IntermediateField.adjoin C (Set.range g)
  let L := IntermediateField.adjoin C (Set.range (fun j => φ (torusVar j)) ∪ Set.range y)
  have hle : L ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact IntermediateField.subset_adjoin C _ ⟨Sum.inl j,rfl⟩
    · rw [hy]
      exact K.add_mem (K.mul_mem (K.algebraMap_mem _) (IntermediateField.subset_adjoin C _
        ⟨Sum.inr false,rfl⟩)) (K.mul_mem (K.algebraMap_mem _) (IntermediateField.subset_adjoin C _
        ⟨Sum.inr true,rfl⟩))
  intro m z hz
  obtain ⟨B,l,hl,hb,hcard⟩ := generators_basis (C := C) g
  let _ : Fintype B := Fintype.ofInjective l hl
  have hmk : #(Fin m) ≤ #B := by
    rw [hcard]
    exact hz.cardinalMk_le_trdeg.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion hle).injective)
  have hmb : m ≤ Fintype.card B := by
    simpa only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] using hmk
  by_contra! hlt
  obtain ⟨i,hi⟩ := projection_in_range hq l hl (hlt.trans_le hmb)
  choose k hk using hi
  have hk' : Function.Injective k := by
    intro a b hab
    exact Subtype.ext (Sum.inl.inj ((hk a).symm.trans ((congrArg l hab).trans (hk b))))
  apply dependent_projection (C₀ := C) hP hQ hcop φ hPx hQx i
  have he : (g ∘ l) ∘ k = fun j : {j : Fin q // j ≠ i} => φ (torusVar j.1) := by
    funext j
    rw [Function.comp_apply, Function.comp_apply, hk]
    rfl
  rw [← he]
  exact hb.comp k hk'

end Manuscript.D26
