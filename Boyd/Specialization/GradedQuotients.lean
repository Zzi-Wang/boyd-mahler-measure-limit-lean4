module

public import Boyd.Specialization.UnimodularMaps
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- If `P ∣ Q` with `Q ≠ 0`, `0 ∈ supp P`, and `supp Q ⊆ V`, then `supp P ⊆ V`. -/
theorem dvd_support_in_subspace {s : ℕ} {P Q : Laurent (Index s)}
    (V : Submodule ℚ (Fin s → ℚ)) (hdvd : P ∣ Q) (hQ : Q ≠ 0)
    (h0 : (0 : Index s) ∈ P.coeff.support)
    (hQV : ∀ v ∈ Q.coeff.support, toRat v ∈ V) :
    ∀ v ∈ P.coeff.support, toRat v ∈ V := by
  obtain ⟨C, rfl⟩ := hdvd
  have hP : P ≠ 0 := left_ne_zero_of_mul hQ
  have hC : C ≠ 0 := right_ne_zero_of_mul hQ
  have hPne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hP (AddMonoidAlgebra.ext (by rw [h, AddMonoidAlgebra.coeff_zero])))
  have hCne : C.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hC (AddMonoidAlgebra.ext (by rw [h, AddMonoidAlgebra.coeff_zero])))
  intro u hu
  by_contra huV
  obtain ⟨φ, hφu, hφV⟩ := Submodule.exists_le_ker_of_notMem huV
  let key (x : Index s) : ℚ ×ₗ Index s := toLex (φ (toRat x), x)
  have key_inj : Function.Injective key := fun x y h => congrArg (fun z => (ofLex z).2) h
  have hφadd : ∀ x y : Index s, φ (toRat (x + y)) = φ (toRat x) + φ (toRat y) := by
    intro x y; change φ (toRatHom (x + y)) = φ (toRatHom x) + φ (toRatHom y)
    rw [map_add, map_add]
  have key_lt_add : ∀ x₁ x₂ y₁ y₂ : Index s,
      key x₁ ≤ key x₂ → key y₁ ≤ key y₂ → (x₁ ≠ x₂ ∨ y₁ ≠ y₂) →
      key (x₁ + y₁) < key (x₂ + y₂) := by
    intro x₁ x₂ y₁ y₂ hx hy hne
    have hlt_or : ∀ a b : Index s, key a ≤ key b → a ≠ b → key a < key b :=
      fun a b hle hab => lt_of_le_of_ne hle (fun he => hab (key_inj he))
    have hx' : φ (toRat x₁) < φ (toRat x₂) ∨ φ (toRat x₁) = φ (toRat x₂) ∧ x₁ ≤ x₂ :=
      Prod.Lex.le_iff.mp hx
    have hy' : φ (toRat y₁) < φ (toRat y₂) ∨ φ (toRat y₁) = φ (toRat y₂) ∧ y₁ ≤ y₂ :=
      Prod.Lex.le_iff.mp hy
    rw [Prod.Lex.lt_iff]
    change φ (toRat (x₁ + y₁)) < φ (toRat (x₂ + y₂)) ∨
      φ (toRat (x₁ + y₁)) = φ (toRat (x₂ + y₂)) ∧ x₁ + y₁ < x₂ + y₂
    rw [hφadd, hφadd]
    rcases hne with hne | hne
    · have hxs : φ (toRat x₁) < φ (toRat x₂) ∨ φ (toRat x₁) = φ (toRat x₂) ∧ x₁ < x₂ :=
        Prod.Lex.lt_iff.mp (hlt_or x₁ x₂ hx hne)
      rcases hxs with h1 | ⟨h1, h2⟩
      · rcases hy' with h3 | ⟨h3, _⟩
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rcases hy' with h3 | ⟨h3, h4⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, add_lt_add_of_lt_of_le h2 h4⟩
    · have hys : φ (toRat y₁) < φ (toRat y₂) ∨ φ (toRat y₁) = φ (toRat y₂) ∧ y₁ < y₂ :=
        Prod.Lex.lt_iff.mp (hlt_or y₁ y₂ hy hne)
      rcases hys with h3 | ⟨h3, h4⟩
      · rcases hx' with h1 | ⟨h1, _⟩
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rcases hx' with h1 | ⟨h1, h2⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, add_lt_add_of_le_of_lt h2 h4⟩
  obtain ⟨pMax, hpMax, hMaxP⟩ := Finset.exists_max_image P.coeff.support key hPne
  obtain ⟨pMin, hpMin, hMinP⟩ := Finset.exists_min_image P.coeff.support key hPne
  obtain ⟨cMax, hcMax, hMaxC⟩ := Finset.exists_max_image C.coeff.support key hCne
  obtain ⟨cMin, hcMin, hMinC⟩ := Finset.exists_min_image C.coeff.support key hCne
  have hmax_mem : pMax + cMax ∈ (P * C).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single pMax]
    · rw [Finsupp.sum_eq_single cMax]
      · rw [ite_eq_left rfl]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hpMax) (Finsupp.mem_support_iff.mp hcMax)
      · intro c _ hne
        exact ite_eq_right (fun h => hne (add_left_cancel h))
      · intro h; simp
    · intro p hp hne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro c hc
      have hlt := key_lt_add p pMax c cMax (hMaxP p (Finsupp.mem_support_iff.mpr hp))
        (hMaxC c hc) (Or.inl hne)
      exact ite_eq_right (fun h => lt_irrefl _ (h ▸ hlt))
    · intro h; simp
  have hmin_mem : pMin + cMin ∈ (P * C).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single pMin]
    · rw [Finsupp.sum_eq_single cMin]
      · rw [ite_eq_left rfl]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hpMin) (Finsupp.mem_support_iff.mp hcMin)
      · intro c _ hne
        exact ite_eq_right (fun h => hne (add_left_cancel h))
      · intro h; simp
    · intro p hp hne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro c hc
      have hlt := key_lt_add pMin p cMin c (hMinP p (Finsupp.mem_support_iff.mpr hp))
        (hMinC c hc) (Or.inl (Ne.symm hne))
      exact ite_eq_right (fun h => lt_irrefl _ (h ▸ hlt))
    · intro h; simp
  have hφMax : φ (toRat (pMax + cMax)) = 0 := LinearMap.mem_ker.mp (hφV (hQV _ hmax_mem))
  have hφMin : φ (toRat (pMin + cMin)) = 0 := LinearMap.mem_ker.mp (hφV (hQV _ hmin_mem))
  rw [hφadd] at hφMax hφMin
  have hle_fst : ∀ a b : Index s, key a ≤ key b → φ (toRat a) ≤ φ (toRat b) := by
    intro a b h
    rcases Prod.Lex.le_iff.mp h with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1
  have h0' : φ (toRat (0 : Index s)) = 0 := by
    change φ (toRatHom 0) = 0; rw [map_zero, map_zero]
  have hP0_lo : φ (toRat pMin) ≤ 0 := h0' ▸ hle_fst _ _ (hMinP 0 h0)
  have hP0_hi : 0 ≤ φ (toRat pMax) := h0' ▸ hle_fst _ _ (hMaxP 0 h0)
  have hPu_lo : φ (toRat pMin) ≤ φ (toRat u) := hle_fst _ _ (hMinP u hu)
  have hPu_hi : φ (toRat u) ≤ φ (toRat pMax) := hle_fst _ _ (hMaxP u hu)
  have hCmm : φ (toRat cMin) ≤ φ (toRat cMax) := hle_fst _ _ (hMinC cMax hcMax)
  exact hφu (by linarith)

section Graded
variable {n : ℕ}

def grade (v : Index (n + 1)) : ℤ := ofLex v 0

theorem lt_zero_of_grade_neg {v : Index (n + 1)} (hv : grade v < 0) : v < 0 :=
  ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, hv⟩

theorem grade_nonneg_of_nonneg {v : Index (n + 1)} (hv : 0 ≤ v) : 0 ≤ grade v := by
  by_contra h
  push Not at h
  exact not_lt_of_ge hv (lt_zero_of_grade_neg h)

abbrev LaurentQ (n : ℕ) := AddMonoidAlgebra ℚ (Index (n + 1))

def layerQ (P : Laurent (Index (n + 1))) (m : ℕ) : LaurentQ n := by
  classical
  exact AddMonoidAlgebra.ofCoeff
    ((P.coeff.filter (fun v => grade v = (m : ℤ))).mapRange (fun (a : ℤ) => (a : ℚ)) (by simp))

theorem layerQ_coeff (P : Laurent (Index (n + 1))) (m : ℕ) (v : Index (n + 1)) :
    (layerQ P m).coeff v = if grade v = (m : ℤ) then (P.coeff v : ℚ) else 0 := by
  classical
  change ((P.coeff.filter (fun w => grade w = (m : ℤ))).mapRange
    (fun (a : ℤ) => (a : ℚ)) (by simp)) v = _
  rw [Finsupp.mapRange_apply, Finsupp.filter_apply]
  split_ifs <;> simp

theorem layerQ_grade {P : Laurent (Index (n + 1))} {m : ℕ} {v : Index (n + 1)}
    (hv : v ∈ (layerQ P m).coeff.support) : grade v = (m : ℤ) := by
  rw [Finsupp.mem_support_iff, layerQ_coeff] at hv
  by_contra hne
  simp [hne] at hv

/-- Formal quotient layers `R_k` of `A / B` graded by the first coordinate. -/
def quotLayer (A B : Laurent (Index (n + 1))) : ℕ → LaurentQ n :=
  Nat.strongRec fun k rec =>
    match k with
    | 0 => AddMonoidAlgebra.single 0 ((A.coeff 0 : ℚ) / (B.coeff 0 : ℚ))
    | k' + 1 =>
      ((B.coeff 0 : ℚ)⁻¹) • (layerQ A (k' + 1) -
        ∑ j : Fin (k' + 1), layerQ B (k' + 1 - j.1) * rec j.1 j.2)

theorem quotLayer_zero (A B : Laurent (Index (n + 1))) :
    quotLayer A B 0 = AddMonoidAlgebra.single 0 ((A.coeff 0 : ℚ) / (B.coeff 0 : ℚ)) := by
  unfold quotLayer
  rw [Nat.strongRec_eq]

theorem quotLayer_succ (A B : Laurent (Index (n + 1))) (k : ℕ) :
    quotLayer A B (k + 1) = ((B.coeff 0 : ℚ)⁻¹) • (layerQ A (k + 1) -
      ∑ j ∈ range (k + 1), layerQ B (k + 1 - j) * quotLayer A B j) := by
  conv_lhs => unfold quotLayer; rw [Nat.strongRec_eq]
  change ((B.coeff 0 : ℚ)⁻¹) • (layerQ A (k + 1) -
      ∑ j : Fin (k + 1), layerQ B (k + 1 - j.1) * quotLayer A B j.1) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => layerQ B (k + 1 - j) * quotLayer A B j)]

theorem mul_grade_support {p q : LaurentQ n} {a b : ℕ}
    (hp : ∀ v ∈ p.coeff.support, grade v = (a : ℤ))
    (hq : ∀ v ∈ q.coeff.support, grade v = (b : ℤ)) :
    ∀ v ∈ (p * q).coeff.support, grade v = ((a + b : ℕ) : ℤ) := by
  intro v hv
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hv
  by_contra hne
  apply hv
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro w hw
  have hu' := hp u hu
  have hw' := hq w hw
  have hneq : u + w ≠ v := fun h => hne (by
    rw [← h]; change ofLex u 0 + ofLex w 0 = _; rw [← grade, ← grade, hu', hw']; push_cast; rfl)
  exact ite_eq_right hneq

theorem coeff_finset_sum_Q {ι : Type*} (S : Finset ι) (f : ι → LaurentQ n) (v : Index (n + 1)) :
    (∑ i ∈ S, f i).coeff v = ∑ i ∈ S, (f i).coeff v := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [sum_cons, sum_cons]
    change (f a).coeff v + (∑ i ∈ t, f i).coeff v = _
    rw [ih]

theorem quotLayer_grade (A B : Laurent (Index (n + 1))) :
    ∀ k : ℕ, ∀ v ∈ (quotLayer A B k).coeff.support, grade v = (k : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [quotLayer_zero]
      intro v hv
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hv
      by_cases h : (0 : Index (n + 1)) = v
      · subst h; rfl
      · exact (hv (ite_eq_right (Ne.symm h))).elim
    | succ k' =>
      rw [quotLayer_succ]
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      have hne : (layerQ A (k' + 1) -
          ∑ j ∈ range (k' + 1), layerQ B (k' + 1 - j) * quotLayer A B j).coeff v ≠ 0 := by
        intro hz
        apply hv
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, hz, mul_zero]
      have hsum : (layerQ A (k' + 1)).coeff v ≠ 0 ∨
          (∑ j ∈ range (k' + 1), layerQ B (k' + 1 - j) * quotLayer A B j).coeff v ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        rw [AddMonoidAlgebra.coeff_sub, sub_apply, h.1, h.2, sub_self]
      rcases hsum with hA | hS
      · exact layerQ_grade (Finsupp.mem_support_iff.mpr hA)
      · have hex : ∃ j ∈ range (k' + 1),
            (layerQ B (k' + 1 - j) * quotLayer A B j).coeff v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hS
          rw [coeff_finset_sum_Q]
          exact Finset.sum_eq_zero hall
        obtain ⟨j, hj, hterm⟩ := hex
        have hg := mul_grade_support (a := k' + 1 - j) (b := j)
          (fun _ hw => layerQ_grade hw) (ih j (mem_range.mp hj)) v
          (Finsupp.mem_support_iff.mpr hterm)
        have hjle : j ≤ k' + 1 := Nat.le_of_lt (mem_range.mp hj)
        rw [Nat.sub_add_cancel hjle] at hg
        exact hg

theorem quotLayer_span {A B : Laurent (Index (n + 1))}
    (hA0 : (0 : Index (n + 1)) ∈ A.coeff.support)
    (hB0 : (0 : Index (n + 1)) ∈ B.coeff.support) :
    ∀ k : ℕ, ∀ v ∈ (quotLayer A B k).coeff.support,
      toRat v ∈ (diffSpace A ⊔ diffSpace B : Submodule ℚ (Fin (n + 1) → ℚ)) := by
  have hmemA : ∀ v ∈ A.coeff.support, toRat v ∈ (diffSpace A ⊔ diffSpace B : Submodule ℚ (Fin (n + 1) → ℚ)) := by
    intro v hv
    apply Submodule.mem_sup_left
    apply Submodule.subset_span
    refine ⟨v, hv, 0, hA0, ?_⟩
    ext i; change (ofLex v i : ℚ) = (ofLex v i : ℚ) - ((0 : ℤ) : ℚ); simp
  have hmemB : ∀ v ∈ B.coeff.support, toRat v ∈ (diffSpace A ⊔ diffSpace B : Submodule ℚ (Fin (n + 1) → ℚ)) := by
    intro v hv
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    refine ⟨v, hv, 0, hB0, ?_⟩
    ext i; change (ofLex v i : ℚ) = (ofLex v i : ℚ) - ((0 : ℤ) : ℚ); simp
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [quotLayer_zero]
      intro v hv
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hv
      by_cases h : (0 : Index (n + 1)) = v
      · subst h; change toRatHom 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
      · exact (hv (ite_eq_right (Ne.symm h))).elim
    | succ k' =>
      rw [quotLayer_succ]
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      have hne : (layerQ A (k' + 1) -
          ∑ j ∈ range (k' + 1), layerQ B (k' + 1 - j) * quotLayer A B j).coeff v ≠ 0 := by
        intro hz; apply hv; rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, hz, mul_zero]
      have hsum : (layerQ A (k' + 1)).coeff v ≠ 0 ∨
          (∑ j ∈ range (k' + 1), layerQ B (k' + 1 - j) * quotLayer A B j).coeff v ≠ 0 := by
        by_contra h; push Not at h; apply hne
        rw [AddMonoidAlgebra.coeff_sub, sub_apply, h.1, h.2, sub_self]
      rcases hsum with hA | hS
      · rw [layerQ_coeff] at hA
        split_ifs at hA with hg
        · exact hmemA v (Finsupp.mem_support_iff.mpr (by exact_mod_cast hA))
        · exact (hA rfl).elim
      · have hex : ∃ j ∈ range (k' + 1),
            (layerQ B (k' + 1 - j) * quotLayer A B j).coeff v ≠ 0 := by
          by_contra hall; push Not at hall; apply hS
          rw [coeff_finset_sum_Q]; exact Finset.sum_eq_zero hall
        obtain ⟨j, hj, hterm⟩ := hex
        rw [AddMonoidAlgebra.coeff_mul] at hterm
        have hex2 : ∃ u ∈ (layerQ B (k' + 1 - j)).coeff.support,
            ∃ w ∈ (quotLayer A B j).coeff.support, u + w = v := by
          by_contra hall; push Not at hall; apply hterm
          rw [Finsupp.sum]
          apply Finset.sum_eq_zero
          intro u hu
          rw [Finsupp.sum]
          apply Finset.sum_eq_zero
          intro w hw
          exact ite_eq_right (hall u hu w hw)
        obtain ⟨u, hu, w, hw, rfl⟩ := hex2
        have huB : u ∈ B.coeff.support := by
          rw [Finsupp.mem_support_iff, layerQ_coeff] at hu
          split_ifs at hu with hg
          · exact Finsupp.mem_support_iff.mpr (by exact_mod_cast hu)
          · exact (hu rfl).elim
        change toRatHom (u + w) ∈ _
        rw [map_add]
        exact Submodule.add_mem _ (hmemB u huB) (ih j (mem_range.mp hj) w hw)

theorem layerQ_zero_eq {P : Laurent (Index (n + 1))}
    (hP : ∀ v ∈ P.coeff.support, grade v = 0 → v = 0) :
    layerQ P 0 = AddMonoidAlgebra.single 0 (P.coeff 0 : ℚ) := by
  ext v
  rw [layerQ_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hv : v = 0
  · subst hv
    have hg0 : grade (0 : Index (n + 1)) = 0 := rfl
    simp [hg0]
  · rw [ite_eq_right hv]
    split_ifs with hg
    · by_contra hne
      have : v ∈ P.coeff.support := Finsupp.mem_support_iff.mpr (by exact_mod_cast hne)
      exact hv (hP v this (by simpa using hg))
    · rfl

theorem quotLayer_conv {A B : Laurent (Index (n + 1))}
    (hB0 : B.coeff 0 ≠ 0)
    (hA : ∀ v ∈ A.coeff.support, grade v = 0 → v = 0)
    (hB : ∀ v ∈ B.coeff.support, grade v = 0 → v = 0) :
    ∀ k : ℕ, ∑ j ∈ range (k + 1), layerQ B (k - j) * quotLayer A B j = layerQ A k := by
  have hB0q : (B.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast hB0
  intro k
  cases k with
  | zero =>
    simp only [Nat.reduceAdd, range_one, sum_singleton, Nat.sub_self, quotLayer_zero,
      layerQ_zero_eq hB, layerQ_zero_eq hA, AddMonoidAlgebra.single_mul_single, add_zero]
    rw [mul_div_cancel₀ _ hB0q]
  | succ k' =>
    rw [sum_range_succ, Nat.sub_self, layerQ_zero_eq hB, quotLayer_succ]
    have hmul : AddMonoidAlgebra.single (0 : Index (n + 1)) (B.coeff 0 : ℚ) *
        ((B.coeff 0 : ℚ)⁻¹ • (layerQ A (k' + 1) -
          ∑ j ∈ range (k' + 1), layerQ B (k' + 1 - j) * quotLayer A B j)) =
        layerQ A (k' + 1) - ∑ j ∈ range (k' + 1), layerQ B (k' + 1 - j) * quotLayer A B j := by
      rw [mul_smul_comm]
      have hsing : AddMonoidAlgebra.single (0 : Index (n + 1)) (B.coeff 0 : ℚ) =
          (B.coeff 0 : ℚ) • (1 : LaurentQ n) := by
        ext v
        change (AddMonoidAlgebra.single (0 : Index (n + 1)) (B.coeff 0 : ℚ)).coeff v =
          (B.coeff 0 : ℚ) * (AddMonoidAlgebra.single (0 : Index (n + 1)) (1 : ℚ)).coeff v
        rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> ring
      rw [hsing, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hB0q, one_smul]
    rw [hmul, add_sub_cancel]

/-- Real convolution identity `f v = ∑_{j ≤ grade v} ∑_u R_j(u) g(v - u)`. -/
theorem act_quot_identity {A B : Laurent (Index (n + 1))}
    (hB0 : B.coeff 0 ≠ 0)
    (hA : ∀ v ∈ A.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (hB : ∀ v ∈ B.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (h : Index (n + 1) → ℝ) (hn : ∀ i < 0, h i = 0)
    (v : Index (n + 1)) (hv : 0 ≤ grade v) :
    act A h v = ∑ j ∈ range ((grade v).toNat + 1),
      (quotLayer A B j).coeff.sum fun u r => (r : ℝ) * act B h (v - u) := by
  have hh : ∀ i, grade i < 0 → h i = 0 := fun i hi => hn i (lt_zero_of_grade_neg hi)
  have hact (P : Laurent (Index (n + 1))) (hP : ∀ w ∈ P.coeff.support, 0 ≤ grade w) (x : Index (n + 1))
      (hx : 0 ≤ grade x) :
      act P h x = ∑ m ∈ range ((grade x).toNat + 1),
        (layerQ P m).coeff.sum fun w c => (c : ℝ) * h (x - w) := by
    have hsplit : ∀ m ∈ range ((grade x).toNat + 1),
        (layerQ P m).coeff.sum (fun w c => (c : ℝ) * h (x - w)) =
        ∑ w ∈ P.coeff.support.filter (fun w => grade w = (m : ℤ)), (P.coeff w : ℝ) * h (x - w) := by
      intro m _
      rw [Finsupp.sum_of_support_subset _ (s := P.coeff.support.filter (fun w => grade w = (m : ℤ)))]
      · apply Finset.sum_congr rfl
        intro w hw
        simp only [mem_filter] at hw
        rw [layerQ_coeff, ite_eq_left hw.2]; norm_cast
      · intro w hw
        rw [Finsupp.mem_support_iff, layerQ_coeff] at hw
        split_ifs at hw with hg
        · exact mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by exact_mod_cast hw), hg⟩
        · exact (hw rfl).elim
      · intro _ _; simp
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_biUnion]
    · unfold act conv
      rw [Finsupp.sum]
      symm
      apply Finset.sum_subset
      · intro w hw
        simp only [mem_biUnion, mem_filter] at hw
        obtain ⟨_, _, hw', _⟩ := hw
        exact hw'
      · intro w hw hnot
        have hgw := hP w hw
        have hgt : grade x < grade w := by
          by_contra hle; push Not at hle
          apply hnot
          rw [mem_biUnion]
          refine ⟨(grade w).toNat, mem_range.mpr (by omega), mem_filter.mpr ⟨hw, by omega⟩⟩
        have hneg : grade (x - w) < 0 := by
          change ofLex x 0 - ofLex w 0 < 0
          change ofLex x 0 < ofLex w 0 at hgt
          omega
        rw [hh _ hneg, mul_zero]
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [mem_filter] at hw₁ hw₂
      exact hne (by omega)
  set K := (grade v).toNat
  have hK : grade v = (K : ℤ) := by omega
  have hconv := quotLayer_conv hB0 (fun w hw => (hA w hw).2) (fun w hw => (hB w hw).2)
  have hterm : ∀ j ∈ range (K + 1),
      (quotLayer A B j).coeff.sum (fun u r => (r : ℝ) * act B h (v - u)) =
      ∑ m ∈ range (K + 1 - j),
        (layerQ B m * quotLayer A B j).coeff.sum (fun z c => (c : ℝ) * h (v - z)) := by
    intro j hj
    have hjle : j ≤ K := Nat.le_of_lt_succ (mem_range.mp hj)
    have hsub : ∀ u ∈ (quotLayer A B j).coeff.support,
        act B h (v - u) = ∑ m ∈ range (K + 1 - j),
          (layerQ B m).coeff.sum (fun w c => (c : ℝ) * h (v - u - w)) := by
      intro u hu
      have hgu := quotLayer_grade A B j u hu
      have hgvu : grade (v - u) = ((K - j : ℕ) : ℤ) := by
        change ofLex v 0 - ofLex u 0 = _
        change ofLex u 0 = (j : ℤ) at hgu
        change ofLex v 0 = (K : ℤ) at hK
        omega
      have heq := hact B (fun w hw => (hB w hw).1) (v - u) (by omega)
      have htoNat : (grade (v - u)).toNat + 1 = K + 1 - j := by omega
      rwa [htoNat] at heq
    rw [Finsupp.sum]
    calc
      ∑ u ∈ (quotLayer A B j).coeff.support, ((quotLayer A B j).coeff u : ℝ) * act B h (v - u)
          = ∑ u ∈ (quotLayer A B j).coeff.support, ∑ m ∈ range (K + 1 - j),
              ((quotLayer A B j).coeff u : ℝ) *
                (layerQ B m).coeff.sum (fun w c => (c : ℝ) * h (v - u - w)) := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [hsub u hu, mul_sum]
      _ = ∑ m ∈ range (K + 1 - j), ∑ u ∈ (quotLayer A B j).coeff.support,
            ((quotLayer A B j).coeff u : ℝ) *
              (layerQ B m).coeff.sum (fun w c => (c : ℝ) * h (v - u - w)) := Finset.sum_comm
      _ = ∑ m ∈ range (K + 1 - j),
            (layerQ B m * quotLayer A B j).coeff.sum (fun z c => (c : ℝ) * h (v - z)) := by
            apply Finset.sum_congr rfl
            intro m _
            let evalL : LaurentQ n →+ ℝ :=
              { toFun := fun p => p.coeff.sum fun z c => (c : ℝ) * h (v - z)
                map_zero' := by simp
                map_add' := fun p q => Finsupp.sum_add_index (by simp) (by intros; push_cast; ring) }
            change _ = evalL (layerQ B m * quotLayer A B j)
            have hmul : ∀ p q : LaurentQ n,
                evalL (p * q) = ∑ u ∈ q.coeff.support, (q.coeff u : ℝ) *
                  p.coeff.sum (fun w c => (c : ℝ) * h (v - u - w)) := by
              intro p q
              induction q using AddMonoidAlgebra.induction_linear with
              | zero => simp [evalL]
              | add q₁ q₂ hq₁ hq₂ =>
                rw [mul_add, map_add, hq₁, hq₂]
                have hf (q₀ : LaurentQ n) : ∑ u ∈ q₀.coeff.support, (q₀.coeff u : ℝ) *
                    p.coeff.sum (fun w c => (c : ℝ) * h (v - u - w)) =
                    q₀.coeff.sum (fun u r => (r : ℝ) *
                      p.coeff.sum (fun w c => (c : ℝ) * h (v - u - w))) := rfl
                rw [hf, hf, hf]
                exact (Finsupp.sum_add_index (by simp) (by intros; push_cast; ring)).symm
              | single u r =>
                induction p using AddMonoidAlgebra.induction_linear with
                | zero => simp [evalL]
                | add p₁ p₂ hp₁ hp₂ =>
                  rw [add_mul, map_add, hp₁, hp₂]
                  have hs1 : ∀ q₀ : LaurentQ n,
                      ∑ x ∈ (AddMonoidAlgebra.single u r : LaurentQ n).coeff.support,
                        ((AddMonoidAlgebra.single u r : LaurentQ n).coeff x : ℝ) *
                          q₀.coeff.sum (fun w c => (c : ℝ) * h (v - x - w)) =
                      (r : ℝ) * q₀.coeff.sum (fun w c => (c : ℝ) * h (v - u - w)) := by
                    intro q₀
                    have hsum_eq : (∑ x ∈ (AddMonoidAlgebra.single u r : LaurentQ n).coeff.support,
                        ((AddMonoidAlgebra.single u r : LaurentQ n).coeff x : ℝ) *
                          q₀.coeff.sum (fun w c => (c : ℝ) * h (v - x - w))) =
                        (AddMonoidAlgebra.single u r : LaurentQ n).coeff.sum
                          (fun x a => (a : ℝ) * q₀.coeff.sum (fun w c => (c : ℝ) * h (v - x - w))) := rfl
                    rw [hsum_eq, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
                  rw [hs1, hs1, hs1, ← mul_add]
                  congr 1
                  exact (Finsupp.sum_add_index (by simp) (by intros; push_cast; ring)).symm
                | single w c =>
                  rw [AddMonoidAlgebra.single_mul_single]
                  have hlhs : evalL (AddMonoidAlgebra.single (w + u) (c * r)) =
                      ((c * r : ℚ) : ℝ) * h (v - (w + u)) := by
                    change (AddMonoidAlgebra.single (w + u) (c * r) : LaurentQ n).coeff.sum
                      (fun z a => (a : ℝ) * h (v - z)) = _
                    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
                  have hrhs : (∑ x ∈ (AddMonoidAlgebra.single u r : LaurentQ n).coeff.support,
                      ((AddMonoidAlgebra.single u r : LaurentQ n).coeff x : ℝ) *
                        (AddMonoidAlgebra.single w c : LaurentQ n).coeff.sum (fun y a => (a : ℝ) * h (v - x - y))) =
                      (r : ℝ) * ((c : ℝ) * h (v - u - w)) := by
                    change (AddMonoidAlgebra.single u r : LaurentQ n).coeff.sum (fun x b =>
                      (b : ℝ) * (AddMonoidAlgebra.single w c : LaurentQ n).coeff.sum
                        (fun y a => (a : ℝ) * h (v - x - y))) = _
                    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
                      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
                  rw [hlhs, hrhs]
                  have hsub : v - (w + u) = v - u - w := by abel
                  rw [hsub]; push_cast; ring
            exact (hmul (layerQ B m) (quotLayer A B j)).symm
  rw [Finset.sum_congr rfl hterm]
  have hreidx : ∑ j ∈ range (K + 1), ∑ m ∈ range (K + 1 - j),
        (layerQ B m * quotLayer A B j).coeff.sum (fun z c => (c : ℝ) * h (v - z)) =
      ∑ k ∈ range (K + 1), ∑ j ∈ range (k + 1),
        (layerQ B (k - j) * quotLayer A B j).coeff.sum (fun z c => (c : ℝ) * h (v - z)) := by
    let F (j m : ℕ) := (layerQ B m * quotLayer A B j).coeff.sum (fun z c => (c : ℝ) * h (v - z))
    change ∑ j ∈ range (K + 1), ∑ m ∈ range (K + 1 - j), F j m =
      ∑ k ∈ range (K + 1), ∑ j ∈ range (k + 1), F j (k - j)
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij (fun p => ⟨p.1 + p.2, p.1⟩)
    · intro p hp
      simp only [mem_sigma, mem_range] at hp ⊢
      omega
    · intro p₁ _ p₂ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨h1, h2⟩ := heq
      exact Sigma.ext h2 (heq_of_eq (by omega))
    · intro q hq
      simp only [mem_coe, mem_sigma, mem_range] at hq
      refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_range]; omega
      · exact Sigma.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ hq.2)) (heq_of_eq rfl)
    · intro p _; dsimp only [F]; rw [Nat.add_sub_cancel_left]
  rw [hreidx]
  have hlin : ∀ k ∈ range (K + 1),
      ∑ j ∈ range (k + 1), (layerQ B (k - j) * quotLayer A B j).coeff.sum (fun z c => (c : ℝ) * h (v - z)) =
      (layerQ A k).coeff.sum (fun z c => (c : ℝ) * h (v - z)) := by
    intro k _
    let evalL : LaurentQ n →+ ℝ :=
      { toFun := fun p => p.coeff.sum fun z c => (c : ℝ) * h (v - z)
        map_zero' := by simp
        map_add' := fun p q => Finsupp.sum_add_index (by simp) (by intros; push_cast; ring) }
    change ∑ j ∈ range (k + 1), evalL (layerQ B (k - j) * quotLayer A B j) = evalL (layerQ A k)
    rw [← map_sum, hconv k]
  rw [Finset.sum_congr rfl hlin]
  exact hact A (fun w hw => (hA w hw).1) v hv

end Graded
end Manuscript.D26
