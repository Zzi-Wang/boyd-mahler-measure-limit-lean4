module

public import Boyd.Specialization.GradedQuotients

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

section GradedDim
variable {n : ℕ}

/-- Restricting a Laurent polynomial to a rational subspace `V`. -/
def restrictSub (P : Laurent (Index (n + 1))) (V : Submodule ℚ (Fin (n + 1) → ℚ)) :
    Laurent (Index (n + 1)) := by
  classical
  exact AddMonoidAlgebra.ofCoeff (P.coeff.filter (fun v => toRat v ∈ V))

open Classical in
theorem restrictSub_coeff (P : Laurent (Index (n + 1))) (V : Submodule ℚ (Fin (n + 1) → ℚ))
    (v : Index (n + 1)) :
    (restrictSub P V).coeff v = if toRat v ∈ V then P.coeff v else 0 := by
  unfold restrictSub
  exact Finsupp.filter_apply (fun w => toRat w ∈ V) P.coeff v

/-- If all `quotLayer A B k` are supported in `V`, then `supp A ⊆ V` and `supp B ⊆ V`. -/
theorem support_in_subspace_of_quot {A B : Laurent (Index (n + 1))}
    (hcop : IsRelPrime A B) (hA0 : A.coeff 0 ≠ 0) (hB0 : B.coeff 0 ≠ 0)
    (hA : ∀ v ∈ A.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (hB : ∀ v ∈ B.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (V : Submodule ℚ (Fin (n + 1) → ℚ))
    (hRV : ∀ k : ℕ, ∀ v ∈ (quotLayer A B k).coeff.support, toRat v ∈ V) :
    diffSpace A ⊔ diffSpace B ≤ V := by
  classical
  let AV := restrictSub A V
  let BV := restrictSub B V
  have hrel : A * BV = B * AV := by
    ext v
    have hcoeff (P Q : Laurent (Index (n + 1))) :
        ((P * Q).coeff v : ℝ) = act P (fun x => (Q.coeff x : ℝ)) v := by
      unfold act conv
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finsupp.sum]
      push_cast
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.sum_eq_single (v - u)]
      · rw [ite_eq_left (add_sub_cancel u v)]
      · intro w _ hne
        rw [ite_eq_right (fun h => hne (by rw [← h, add_sub_cancel_left]))]
      · intro _; simp
    have hAV_supp : ∀ w ∈ AV.coeff.support, 0 ≤ grade w := by
      intro w hw
      rw [Finsupp.mem_support_iff, restrictSub_coeff] at hw
      split_ifs at hw with hV
      · exact (hA w (Finsupp.mem_support_iff.mpr hw)).1
      · exact (hw rfl).elim
    have hBV_supp : ∀ w ∈ BV.coeff.support, 0 ≤ grade w := by
      intro w hw
      rw [Finsupp.mem_support_iff, restrictSub_coeff] at hw
      split_ifs at hw with hV
      · exact (hB w (Finsupp.mem_support_iff.mpr hw)).1
      · exact (hw rfl).elim
    by_cases hv : 0 ≤ grade v
    · suffices hR : ((A * BV).coeff v : ℝ) = ((B * AV).coeff v : ℝ) by exact_mod_cast hR
      rw [hcoeff A BV, hcoeff B AV]
      have hBV_neg : ∀ i < 0, (BV.coeff i : ℝ) = 0 := by
        intro i hi
        by_contra hne
        have hmem : i ∈ BV.coeff.support := Finsupp.mem_support_iff.mpr (by exact_mod_cast hne)
        have hg := hBV_supp i hmem
        have h1 : (0 : Index (n + 1)) ≤ i := by
          by_cases h0 : grade i = 0
          · rw [Finsupp.mem_support_iff, restrictSub_coeff] at hmem
            split_ifs at hmem with hV
            · rw [(hB i (Finsupp.mem_support_iff.mpr hmem)).2 h0]
            · exact (hmem rfl).elim
          · exact le_of_lt ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, by change 0 < grade i; omega⟩
        exact not_lt_of_ge h1 hi
      rw [act_quot_identity hB0 hA hB _ hBV_neg v hv]
      have hAV_eq : ∀ x, 0 ≤ grade x →
          (AV.coeff x : ℝ) = if toRat x ∈ V then
            ∑ j ∈ range ((grade x).toNat + 1),
              (quotLayer A B j).coeff.sum fun u r => (r : ℝ) * (BV.coeff (x - u) : ℝ)
            else 0 := by
        intro x hx
        rw [restrictSub_coeff]
        split_ifs with hxV
        · have h1 : (A.coeff x : ℝ) = act A (fun w => if w = 0 then (1 : ℝ) else 0) x := by
            unfold act conv
            rw [Finsupp.sum_eq_single x]
            · simp
            · intro b _ hne; simp [sub_eq_zero.not.mpr (Ne.symm hne)]
            · simp
          rw [h1, act_quot_identity hB0 hA hB _ (fun i hi => ite_eq_right hi.ne) x hx]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finsupp.sum, Finsupp.sum]
          apply Finset.sum_congr rfl
          intro u hu
          have huV : toRat u ∈ V := hRV j u hu
          have hxuV : toRat (x - u) ∈ V := by
            change toRatHom (x - u) ∈ V; rw [map_sub]; exact Submodule.sub_mem V hxV huV
          have hB1 : act B (fun w => if w = 0 then (1 : ℝ) else 0) (x - u) = (B.coeff (x - u) : ℝ) := by
            unfold act conv
            rw [Finsupp.sum_eq_single (x - u)]
            · simp
            · intro b _ hne; simp [sub_eq_zero.not.mpr (Ne.symm hne)]
            · simp
          rw [hB1, restrictSub_coeff, ite_eq_left hxuV]
        · simp
      unfold act conv
      rw [Finsupp.sum]
      calc
        ∑ j ∈ range ((grade v).toNat + 1),
            (quotLayer A B j).coeff.sum (fun u r =>
              (r : ℝ) * B.coeff.sum (fun w c => (c : ℝ) * (BV.coeff (v - u - w) : ℝ)))
          = ∑ w ∈ B.coeff.support, (B.coeff w : ℝ) *
              (∑ j ∈ range ((grade v).toNat + 1),
                (quotLayer A B j).coeff.sum (fun u r => (r : ℝ) * (BV.coeff (v - w - u) : ℝ))) := by
            simp_rw [Finsupp.sum, mul_sum]
            have hcomm : ∑ j ∈ range ((grade v).toNat + 1),
                ∑ u ∈ (quotLayer A B j).coeff.support,
                  ∑ w ∈ B.coeff.support,
                    ((quotLayer A B j).coeff u : ℝ) * ((B.coeff w : ℝ) * (BV.coeff (v - u - w) : ℝ)) =
                ∑ w ∈ B.coeff.support,
                  ∑ j ∈ range ((grade v).toNat + 1),
                    ∑ u ∈ (quotLayer A B j).coeff.support,
                      ((quotLayer A B j).coeff u : ℝ) * ((B.coeff w : ℝ) * (BV.coeff (v - u - w) : ℝ)) := by
              trans ∑ j ∈ range ((grade v).toNat + 1), ∑ w ∈ B.coeff.support,
                  ∑ u ∈ (quotLayer A B j).coeff.support,
                    ((quotLayer A B j).coeff u : ℝ) * ((B.coeff w : ℝ) * (BV.coeff (v - u - w) : ℝ))
              · apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
              · exact Finset.sum_comm
            rw [hcomm]
            apply Finset.sum_congr rfl
            intro w _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro u _
            rw [show v - u - w = v - w - u by abel]; ring
        _ = ∑ w ∈ B.coeff.support, (B.coeff w : ℝ) * (AV.coeff (v - w) : ℝ) := by
            apply Finset.sum_congr rfl
            intro w hw
            congr 1
            by_cases hvw : 0 ≤ grade (v - w)
            · rw [hAV_eq (v - w) hvw]
              split_ifs with hV
              · have hle : (grade (v - w)).toNat + 1 ≤ (grade v).toNat + 1 := by
                  have hgw := (hB w hw).1
                  have : grade (v - w) = grade v - grade w := rfl
                  omega
                symm
                apply Finset.sum_subset (Finset.range_mono hle)
                intro j hj hnot
                rw [Finsupp.sum]
                apply Finset.sum_eq_zero
                intro u hu
                have hgu := quotLayer_grade A B j u hu
                have hneg : grade (v - w - u) < 0 := by
                  have : grade (v - w - u) = grade (v - w) - grade u := rfl
                  simp only [mem_range] at hj hnot
                  omega
                have h0 : BV.coeff (v - w - u) = 0 := by
                  by_contra hne
                  have := hBV_supp _ (Finsupp.mem_support_iff.mpr hne)
                  omega
                simp [h0]
              · apply Finset.sum_eq_zero
                intro j _
                rw [Finsupp.sum]
                apply Finset.sum_eq_zero
                intro u hu
                have huV : toRat u ∈ V := hRV j u hu
                have hnotV : toRat (v - w - u) ∉ V := by
                  intro hm
                  apply hV
                  have heq : toRat (v - w) = toRat (v - w - u) + toRat u := by
                    change toRatHom (v - w) = toRatHom (v - w - u) + toRatHom u
                    rw [← map_add]; congr 1; abel
                  rw [heq]; exact Submodule.add_mem V hm huV
                rw [restrictSub_coeff, ite_eq_right hnotV]; simp
            · push Not at hvw
              have hAV0 : AV.coeff (v - w) = 0 := by
                by_contra hne; have := hAV_supp _ (Finsupp.mem_support_iff.mpr hne); omega
              rw [hAV0, Int.cast_zero]
              apply Finset.sum_eq_zero
              intro j _
              rw [Finsupp.sum]
              apply Finset.sum_eq_zero
              intro u hu
              have hgu := quotLayer_grade A B j u hu
              have hneg : grade (v - w - u) < 0 := by
                have : grade (v - w - u) = grade (v - w) - grade u := rfl; omega
              have hBV0 : BV.coeff (v - w - u) = 0 := by
                by_contra hne; have := hBV_supp _ (Finsupp.mem_support_iff.mpr hne); omega
              simp [hBV0]
    · push Not at hv
      have h0 : ∀ P Q : Laurent (Index (n + 1)),
          (∀ w ∈ P.coeff.support, 0 ≤ grade w) → (∀ w ∈ Q.coeff.support, 0 ≤ grade w) →
          (P * Q).coeff v = 0 := by
        intro P Q hP hQ
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro w hw
        have hu' := hP u hu
        have hw' := hQ w hw
        have hne : u + w ≠ v := fun h => by
          have : grade (u + w) = grade u + grade w := rfl
          rw [h] at this; omega
        exact ite_eq_right hne
      rw [h0 A BV (fun w hw => (hA w hw).1) hBV_supp, h0 B AV (fun w hw => (hB w hw).1) hAV_supp]
  let eqv : (Fin (n + 1) → ℤ) ≃+ Index (n + 1) := ⟨toLex, fun _ _ => rfl⟩
  let _ : UniqueFactorizationMonoid (Laurent (Index (n + 1))) :=
    (AddMonoidAlgebra.domCongr ℤ ℤ eqv).toMulEquiv.uniqueFactorizationMonoid
      (FirstLimit.Sparse.laurent_ufd _)
  have h0V : toRat (0 : Index (n + 1)) ∈ V := by
    change toRatHom 0 ∈ V; rw [map_zero]; exact Submodule.zero_mem V
  have hBV_ne : BV ≠ 0 := by
    intro hz
    have h0 : BV.coeff 0 = 0 := by rw [hz]; rfl
    rw [restrictSub_coeff, ite_eq_left h0V] at h0
    exact hB0 h0
  have hAV_ne : AV ≠ 0 := by
    intro hz
    have h0 : AV.coeff 0 = 0 := by rw [hz]; rfl
    rw [restrictSub_coeff, ite_eq_left h0V] at h0
    exact hA0 h0
  have hAdvd : A ∣ AV := hcop.dvd_of_dvd_mul_left (show A ∣ B * AV by rw [← hrel]; exact dvd_mul_right _ _)
  have hBdvd : B ∣ BV := hcop.symm.dvd_of_dvd_mul_left (show B ∣ A * BV by rw [hrel]; exact dvd_mul_right _ _)
  have hAV_in : ∀ w ∈ AV.coeff.support, toRat w ∈ V := by
    intro w hw; rw [Finsupp.mem_support_iff, restrictSub_coeff] at hw
    by_contra hnot; rw [ite_eq_right hnot] at hw; exact hw rfl
  have hBV_in : ∀ w ∈ BV.coeff.support, toRat w ∈ V := by
    intro w hw; rw [Finsupp.mem_support_iff, restrictSub_coeff] at hw
    by_contra hnot; rw [ite_eq_right hnot] at hw; exact hw rfl
  have hA_in := dvd_support_in_subspace V hAdvd hAV_ne (Finsupp.mem_support_iff.mpr hA0) hAV_in
  have hB_in := dvd_support_in_subspace V hBdvd hBV_ne (Finsupp.mem_support_iff.mpr hB0) hBV_in
  apply sup_le
  · unfold diffSpace; rw [Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Submodule.sub_mem V (hA_in u hu) (hA_in v hv)
  · unfold diffSpace; rw [Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Submodule.sub_mem V (hB_in u hu) (hB_in v hv)

/-- Draft 26, Lemma `le:leading` (tsum form for arbitrary `h ∈ ℓ²` supported on `≥ 0`). -/
theorem leading_step {A B : Laurent (Index (n + 1))}
    (hcop : IsRelPrime A B) (hA0 : A.coeff 0 ≠ 0) (hB0 : B.coeff 0 ≠ 0)
    (hA : ∀ v ∈ A.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (hB : ∀ v ∈ B.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (V : Submodule ℚ (Fin (n + 1) → ℚ))
    (hnot : ¬(diffSpace A ⊔ diffSpace B ≤ V)) :
    ∃ m₀ : Index (n + 1), toRat m₀ ∈ (diffSpace A ⊔ diffSpace B : Submodule ℚ (Fin (n + 1) → ℚ)) ∧
      toRat m₀ ∉ V ∧
      ∀ (h : Index (n + 1) → ℝ), h 0 = 1 → (∀ i < 0, h i = 0) →
        Summable (fun v => (act A h v) ^ 2) → Summable (fun v => (act B h v) ^ 2) →
        1 ≤ |∑' v : {w : Index (n + 1) // toRat w ∈ V},
          (act A h (m₀ - v.1) * act B h v.1 - act B h (m₀ - v.1) * act A h v.1)| := by
  classical
  have hex : ∃ k : ℕ, ∃ v ∈ (quotLayer A B k).coeff.support, toRat v ∉ V := by
    by_contra hall
    push Not at hall
    exact hnot (support_in_subspace_of_quot hcop hA0 hB0 hA hB V hall)
  let k := Nat.find hex
  have hk_spec : ∃ v ∈ (quotLayer A B k).coeff.support, toRat v ∉ V := Nat.find_spec hex
  have hk_min : ∀ j < k, ∀ v ∈ (quotLayer A B j).coeff.support, toRat v ∈ V := by
    intro j hj v hv
    by_contra hnv
    exact Nat.find_min hex hj ⟨v, hv, hnv⟩
  let S_out := (quotLayer A B k).coeff.support.filter (fun v => toRat v ∉ V)
  have hSne : S_out.Nonempty := by
    obtain ⟨v, hv, hnv⟩ := hk_spec
    exact ⟨v, mem_filter.mpr ⟨hv, hnv⟩⟩
  let m₀ := S_out.min' hSne
  have hm₀_mem : m₀ ∈ S_out := min'_mem S_out hSne
  have hm₀_supp : m₀ ∈ (quotLayer A B k).coeff.support := (mem_filter.mp hm₀_mem).1
  have hm₀_notV : toRat m₀ ∉ V := (mem_filter.mp hm₀_mem).2
  have hm₀_grade : grade m₀ = (k : ℤ) := quotLayer_grade A B k m₀ hm₀_supp
  have hm₀_span : toRat m₀ ∈ (diffSpace A ⊔ diffSpace B : Submodule ℚ (Fin (n + 1) → ℚ)) :=
    quotLayer_span (Finsupp.mem_support_iff.mpr hA0) (Finsupp.mem_support_iff.mpr hB0) k m₀ hm₀_supp
  have h0V : toRat (0 : Index (n + 1)) ∈ V := by
    change toRatHom 0 ∈ V; rw [map_zero]; exact Submodule.zero_mem V
  have hk_pos : 0 < k := by
    by_contra hzk
    have hk0 : k = 0 := by omega
    apply hm₀_notV
    rw [hk0, quotLayer_zero, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hm₀_supp
    by_cases h0' : m₀ = 0
    · rwa [h0']
    · exact (hm₀_supp (ite_eq_right h0')).elim
  have hm₀_pos : (0 : Index (n + 1)) < m₀ :=
    ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, by change 0 < grade m₀; omega⟩
  have hexact : ∀ (h : Index (n + 1) → ℝ), h 0 = 1 → (∀ i < 0, h i = 0) →
      Summable (fun v => (act A h v) ^ 2) → Summable (fun v => (act B h v) ^ 2) →
      (∑' v : {w : Index (n + 1) // toRat w ∈ V},
        (act A h (m₀ - v.1) * act B h v.1 - act B h (m₀ - v.1) * act A h v.1)) =
      ((B.coeff 0 : ℝ) ^ 2) * ((quotLayer A B k).coeff m₀ : ℝ) := by
    intro h h0 hn hf hg
    set f := act A h
    set g := act B h
    have hnonneg_act : ∀ (P : Laurent (Index (n + 1))),
        (∀ w ∈ P.coeff.support, 0 ≤ grade w ∧ (grade w = 0 → w = 0)) →
        ∀ x < 0, act P h x = 0 := by
      intro P hP x hx
      unfold act conv
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro w hw
      have hgw := hP w hw
      have hw0 : (0 : Index (n + 1)) ≤ w := by
        by_cases h0' : grade w = 0
        · rw [hgw.2 h0']
        · exact le_of_lt ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, by change 0 < grade w; omega⟩
      rw [hn (x - w) (sub_neg.mpr (lt_of_lt_of_le hx hw0)), mul_zero]
    have hf0 : ∀ x < 0, f x = 0 := hnonneg_act A hA
    have hg0 : ∀ x < 0, g x = 0 := hnonneg_act B hB
    have hg_zero : g 0 = (B.coeff 0 : ℝ) := by
      unfold g act conv
      rw [Finsupp.sum_eq_single 0]
      · simp [h0]
      · intro w hw hne
        have hgw := hB w (Finsupp.mem_support_iff.mpr hw)
        have hwpos : (0 : Index (n + 1)) < w := by
          by_cases hg0' : grade w = 0
          · exact (hne (hgw.2 hg0')).elim
          · exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, by change 0 < grade w; omega⟩
        rw [hn (0 - w) (by simpa using hwpos), mul_zero]
      · simp
    let rIn (j : ℕ) : LaurentQ n :=
      AddMonoidAlgebra.ofCoeff ((quotLayer A B j).coeff.filter (fun u => toRat u ∈ V))
    let rOut (j : ℕ) : LaurentQ n :=
      AddMonoidAlgebra.ofCoeff ((quotLayer A B j).coeff.filter (fun u => toRat u ∉ V))
    have hrIn_supp : ∀ j u, u ∈ (rIn j).coeff.support →
        u ∈ (quotLayer A B j).coeff.support ∧ toRat u ∈ V := by
      intro j u hu
      rw [Finsupp.mem_support_iff] at hu
      simp only [rIn, Finsupp.filter_apply] at hu
      split_ifs at hu with hV
      · exact ⟨Finsupp.mem_support_iff.mpr hu, hV⟩
      · exact (hu rfl).elim
    have hrOut_supp : ∀ j u, u ∈ (rOut j).coeff.support →
        u ∈ (quotLayer A B j).coeff.support ∧ toRat u ∉ V := by
      intro j u hu
      rw [Finsupp.mem_support_iff] at hu
      simp only [rOut, Finsupp.filter_apply] at hu
      by_cases hnv : toRat u ∉ V
      · rw [ite_eq_left hnv] at hu
        exact ⟨Finsupp.mem_support_iff.mpr hu, hnv⟩
      · rw [ite_eq_right hnv] at hu
        exact (hu rfl).elim
    have hrIn_nonneg : ∀ j u, u ∈ (rIn j).coeff.support → (0 : Index (n + 1)) ≤ u := by
      intro j u hu
      have hu' := (hrIn_supp j u hu).1
      have hgu := quotLayer_grade A B j u hu'
      by_cases hj0 : j = 0
      · rw [hj0, quotLayer_zero, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply] at hu'
        by_cases h0' : u = 0
        · rw [h0']
        · exact (hu' (ite_eq_right h0')).elim
      · exact le_of_lt ⟨0, fun i hi => (Fin.not_lt_zero i hi).elim, by change 0 < grade u; omega⟩
    let fIn (x : Index (n + 1)) : ℝ :=
      ∑ j ∈ range (k + 1), (rIn j).coeff.sum fun u r => (r : ℝ) * g (x - u)
    let fOut (x : Index (n + 1)) : ℝ :=
      ∑ j ∈ range (k + 1), (rOut j).coeff.sum fun u r => (r : ℝ) * g (x - u)
    have hsplit_f : ∀ x : Index (n + 1), grade x ≤ (k : ℤ) → f x = fIn x + fOut x := by
      intro x hx
      by_cases hx0 : 0 ≤ grade x
      · rw [show f x = act A h x from rfl, act_quot_identity hB0 hA hB h hn x hx0]
        have hle : (grade x).toNat + 1 ≤ k + 1 := by omega
        have hext : ∑ j ∈ range ((grade x).toNat + 1),
              (quotLayer A B j).coeff.sum (fun u r => (r : ℝ) * g (x - u)) =
            ∑ j ∈ range (k + 1),
              (quotLayer A B j).coeff.sum (fun u r => (r : ℝ) * g (x - u)) := by
          apply Finset.sum_subset (Finset.range_mono hle)
          intro j hj hnotj
          rw [Finsupp.sum]
          apply Finset.sum_eq_zero
          intro u hu
          have hgu := quotLayer_grade A B j u hu
          simp only [mem_range] at hj hnotj
          have hneg : grade (x - u) < 0 := by
            have : grade (x - u) = grade x - grade u := rfl; omega
          rw [hg0 _ (lt_zero_of_grade_neg hneg), mul_zero]
        rw [hext, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hqadd : (quotLayer A B j).coeff = (rIn j).coeff + (rOut j).coeff := by
          ext u
          simp only [rIn, rOut, add_apply, Finsupp.filter_apply]
          split_ifs <;> simp
        rw [hqadd, Finsupp.sum_add_index (by simp) (by intros; push_cast; ring)]
      · push Not at hx0
        rw [hf0 _ (lt_zero_of_grade_neg hx0)]
        have hz : ∀ (Q : ℕ → LaurentQ n),
            (∀ j ∈ range (k + 1), ∀ u ∈ (Q j).coeff.support, grade u = (j : ℤ)) →
            ∑ j ∈ range (k + 1), (Q j).coeff.sum (fun u r => (r : ℝ) * g (x - u)) = 0 := by
          intro Q hQ
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finsupp.sum]
          apply Finset.sum_eq_zero
          intro u hu
          have hgu := hQ j hj u hu
          have hneg : grade (x - u) < 0 := by
            have : grade (x - u) = grade x - grade u := rfl; omega
          rw [hg0 _ (lt_zero_of_grade_neg hneg), mul_zero]
        have h1 : fIn x = 0 := hz rIn (fun j _ u hu => quotLayer_grade A B j u (hrIn_supp j u hu).1)
        have h2 : fOut x = 0 := hz rOut (fun j _ u hu => quotLayer_grade A B j u (hrOut_supp j u hu).1)
        rw [h1, h2, add_zero]
    have hrOut_ge : ∀ j ∈ range (k + 1), ∀ u ∈ (rOut j).coeff.support,
        j = k ∧ m₀ ≤ u := by
      intro j hj u hu
      have hu' := hrOut_supp j u hu
      have hjk : j = k := by
        by_contra hne
        have hlt : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) hne
        exact hu'.2 (hk_min j hlt u hu'.1)
      subst hjk
      exact ⟨rfl, min'_le S_out u (mem_filter.mpr hu')⟩
    have hfIn_neg : ∀ x < 0, fIn x = 0 := by
      intro x hx
      apply Finset.sum_eq_zero
      intro j _
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro u hu
      rw [hg0 (x - u) (sub_neg.mpr (lt_of_lt_of_le hx (hrIn_nonneg j u hu))), mul_zero]
    have hterm_eq : ∀ v : {w : Index (n + 1) // toRat w ∈ V},
        f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1 =
        (fIn (m₀ - v.1) * g v.1 - g (m₀ - v.1) * fIn v.1) +
        (if v.1 = 0 then ((B.coeff 0 : ℝ) ^ 2) * ((quotLayer A B k).coeff m₀ : ℝ) else 0) := by
      intro v
      by_cases hv0 : 0 ≤ v.1
      · by_cases hvm : v.1 ≤ m₀
        · have hgv : grade v.1 ≤ (k : ℤ) := by
            have h1 := grade_nonneg_of_nonneg (sub_nonneg.mpr hvm)
            have : grade (m₀ - v.1) = grade m₀ - grade v.1 := rfl; omega
          have hgmv : grade (m₀ - v.1) ≤ (k : ℤ) := by
            have h1 := grade_nonneg_of_nonneg hv0
            have : grade (m₀ - v.1) = grade m₀ - grade v.1 := rfl; omega
          rw [hsplit_f (m₀ - v.1) hgmv, hsplit_f v.1 hgv]
          have hfOut_v : fOut v.1 = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finsupp.sum]
            apply Finset.sum_eq_zero
            intro u hu
            have ⟨_, hmu⟩ := hrOut_ge j hj u hu
            have hlt : v.1 < u := lt_of_lt_of_le
              (lt_of_le_of_ne hvm (fun heq => hm₀_notV (heq ▸ v.2))) hmu
            rw [hg0 (v.1 - u) (sub_neg.mpr hlt), mul_zero]
          have hfOut_mv : fOut (m₀ - v.1) * g v.1 =
              if v.1 = 0 then ((B.coeff 0 : ℝ) ^ 2) * ((quotLayer A B k).coeff m₀ : ℝ) else 0 := by
            by_cases hzv : v.1 = 0
            · rw [ite_eq_left hzv, hzv, sub_zero, hg_zero]
              have hval : fOut m₀ = ((quotLayer A B k).coeff m₀ : ℝ) * (B.coeff 0 : ℝ) := by
                unfold fOut
                rw [Finset.sum_eq_single k]
                · rw [Finsupp.sum_eq_single m₀]
                  · rw [sub_self, hg_zero]
                    simp only [rOut, Finsupp.filter_apply, ite_eq_left hm₀_notV]
                  · intro u hu hne
                    have ⟨_, hmu⟩ := hrOut_ge k (mem_range.mpr (Nat.lt_succ_self k)) u
                      (Finsupp.mem_support_iff.mpr hu)
                    have hlt : m₀ < u := lt_of_le_of_ne hmu (Ne.symm hne)
                    rw [hg0 (m₀ - u) (sub_neg.mpr hlt), mul_zero]
                  · simp
                · intro j hj hne
                  rw [Finsupp.sum]
                  apply Finset.sum_eq_zero
                  intro u hu
                  exact (hne (hrOut_ge j hj u hu).1).elim
                · intro hk; exact (hk (mem_range.mpr (Nat.lt_succ_self k))).elim
              rw [hval]; ring
            · rw [ite_eq_right hzv]
              have hvpos : (0 : Index (n + 1)) < v.1 := lt_of_le_of_ne hv0 (Ne.symm hzv)
              have h0 : fOut (m₀ - v.1) = 0 := by
                apply Finset.sum_eq_zero
                intro j hj
                rw [Finsupp.sum]
                apply Finset.sum_eq_zero
                intro u hu
                have ⟨_, hmu⟩ := hrOut_ge j hj u hu
                have hlt : m₀ - v.1 - u < 0 := by
                  have : m₀ - v.1 < m₀ := sub_lt_self m₀ hvpos
                  exact sub_neg.mpr (lt_of_lt_of_le this hmu)
                rw [hg0 _ hlt, mul_zero]
              rw [h0, zero_mul]
          rw [hfOut_v, add_zero, add_mul, hfOut_mv]
          ring
        · push Not at hvm
          have hzv : v.1 ≠ 0 := fun hz => not_lt_of_ge hm₀_pos.le (hz ▸ hvm)
          have hmv : m₀ - v.1 < 0 := sub_neg.mpr hvm
          rw [ite_eq_right hzv, add_zero, hf0 _ hmv, hg0 _ hmv, hfIn_neg _ hmv]
          ring
      · push Not at hv0
        rw [ite_eq_right hv0.ne, add_zero, hf0 _ hv0, hg0 _ hv0, hfIn_neg _ hv0]
        ring
    have hsum_pair : ∀ (a b : Index (n + 1) → ℝ),
        Summable (fun x => (a x) ^ 2) → Summable (fun x => (b x) ^ 2) →
        Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} => a v.1 * b v.1) := by
      intro a b ha hb
      apply Summable.of_norm_bounded (g := fun v : {w : Index (n + 1) // toRat w ∈ V} => (a v.1) ^ 2 + (b v.1) ^ 2)
      · exact (ha.subtype _).add (hb.subtype _)
      · intro v
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|a v.1| - |b v.1|), sq_abs (a v.1), sq_abs (b v.1)]
    have hshift_sq : ∀ (c : Index (n + 1)), Summable (fun x => (g (c - x)) ^ 2) := fun c =>
      (Equiv.subLeft c).summable_iff.mpr hg
    have hshift_sq' : ∀ (c : Index (n + 1)), Summable (fun x => (g (x - c)) ^ 2) := fun c =>
      (Equiv.subRight c).summable_iff.mpr hg
    have hs_inner : ∀ j ∈ range (k + 1), ∀ u ∈ (rIn j).coeff.support,
        Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
          ((rIn j).coeff u : ℝ) * g (m₀ - v.1 - u) * g v.1 -
          g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u))) := by
      intro j _ u _
      have h1 := hsum_pair (fun x => g (m₀ - u - x)) g (hshift_sq (m₀ - u)) hg
      have h2 := hsum_pair (fun x => g (m₀ - x)) (fun x => g (x - u)) (hshift_sq m₀) (hshift_sq' u)
      apply Summable.sub
      · simpa [mul_assoc, show ∀ x : Index (n + 1), m₀ - x - u = m₀ - u - x from fun x => by abel] using
          h1.mul_left ((rIn j).coeff u : ℝ)
      · have : (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
            g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u))) =
            (fun v => ((rIn j).coeff u : ℝ) * (g (m₀ - v.1) * g (v.1 - u))) := by funext v; ring
        rw [this]; exact h2.mul_left _
    have hcancel_term : ∀ j ∈ range (k + 1), ∀ u ∈ (rIn j).coeff.support,
        (∑' v : {w : Index (n + 1) // toRat w ∈ V},
          (((rIn j).coeff u : ℝ) * g (m₀ - v.1 - u) * g v.1 -
           g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u)))) = 0 := by
      intro j _ u hu
      have huV : toRat u ∈ V := (hrIn_supp j u hu).2
      have hs1 : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
          ((rIn j).coeff u : ℝ) * g (m₀ - v.1 - u) * g v.1) := by
        have h1 := hsum_pair (fun x => g (m₀ - u - x)) g (hshift_sq (m₀ - u)) hg
        simpa [mul_assoc, show ∀ x : Index (n + 1), m₀ - x - u = m₀ - u - x from fun x => by abel] using
          h1.mul_left ((rIn j).coeff u : ℝ)
      have hs2 : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
          g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u))) := by
        have h2 := hsum_pair (fun x => g (m₀ - x)) (fun x => g (x - u)) (hshift_sq m₀) (hshift_sq' u)
        have : (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
            g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u))) =
            (fun v => ((rIn j).coeff u : ℝ) * (g (m₀ - v.1) * g (v.1 - u))) := by
          funext v; ring
        rw [this]; exact h2.mul_left _
      rw [Summable.tsum_sub hs1 hs2]
      let eV : {w : Index (n + 1) // toRat w ∈ V} ≃ {w : Index (n + 1) // toRat w ∈ V} :=
        { toFun := fun v => ⟨v.1 + u, by
            change toRatHom (v.1 + u) ∈ V; rw [map_add]; exact Submodule.add_mem V v.2 huV⟩
          invFun := fun v => ⟨v.1 - u, by
            change toRatHom (v.1 - u) ∈ V; rw [map_sub]; exact Submodule.sub_mem V v.2 huV⟩
          left_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 u)
          right_inv := fun v => Subtype.ext (sub_add_cancel v.1 u) }
      rw [← eV.tsum_eq (fun v => g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u)))]
      have heq : (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
          g (m₀ - (eV v).1) * (((rIn j).coeff u : ℝ) * g ((eV v).1 - u))) =
          (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
          ((rIn j).coeff u : ℝ) * g (m₀ - v.1 - u) * g v.1) := by
        funext v
        change g (m₀ - (v.1 + u)) * (((rIn j).coeff u : ℝ) * g (v.1 + u - u)) = _
        rw [add_sub_cancel_right, show m₀ - (v.1 + u) = m₀ - v.1 - u by abel]; ring
      rw [heq, sub_self]
    have hexp : ∀ v : {w : Index (n + 1) // toRat w ∈ V},
        fIn (m₀ - v.1) * g v.1 - g (m₀ - v.1) * fIn v.1 =
        ∑ j ∈ range (k + 1), ∑ u ∈ (rIn j).coeff.support,
          (((rIn j).coeff u : ℝ) * g (m₀ - v.1 - u) * g v.1 -
           g (m₀ - v.1) * (((rIn j).coeff u : ℝ) * g (v.1 - u))) := by
      intro v
      simp only [fIn, Finsupp.sum, sum_mul, mul_sum, ← Finset.sum_sub_distrib]
    have hs_in : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
        fIn (m₀ - v.1) * g v.1 - g (m₀ - v.1) * fIn v.1) := by
      simp_rw [hexp]
      exact summable_sum (fun j hj => summable_sum (fun u hu => hs_inner j hj u hu))
    have hcancel : (∑' v : {w : Index (n + 1) // toRat w ∈ V},
        (fIn (m₀ - v.1) * g v.1 - g (m₀ - v.1) * fIn v.1)) = 0 := by
      simp_rw [hexp]
      rw [Summable.tsum_finsetSum (fun j hj => summable_sum (fun u hu => hs_inner j hj u hu))]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Summable.tsum_finsetSum (fun u hu => hs_inner j hj u hu)]
      exact Finset.sum_eq_zero (fun u hu => hcancel_term j hj u hu)
    simp_rw [hterm_eq]
    have hs_delta : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
        if v.1 = 0 then ((B.coeff 0 : ℝ) ^ 2) * ((quotLayer A B k).coeff m₀ : ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := {⟨0, h0V⟩})
      intro v hv
      simp only [mem_singleton] at hv
      exact ite_eq_right (fun h0 => hv (Subtype.ext h0))
    rw [Summable.tsum_add hs_in hs_delta, hcancel, zero_add]
    rw [tsum_eq_single (⟨0, h0V⟩ : {w : Index (n + 1) // toRat w ∈ V})]
    · simp
    · intro v hv
      exact ite_eq_right (fun h0 => hv (Subtype.ext h0))
  have hint : ∃ z : ℤ, z ≠ 0 ∧ (z : ℝ) = ((B.coeff 0 : ℝ) ^ 2) * ((quotLayer A B k).coeff m₀ : ℝ) := by
    let δ : Index (n + 1) → ℝ := fun i => if i = 0 then 1 else 0
    have hδf : ∀ x, act A δ x = (A.coeff x : ℝ) := by
      intro x; unfold act conv
      rw [Finsupp.sum_eq_single x]
      · simp [δ]
      · intro b _ hne; simp [δ, sub_eq_zero.not.mpr (Ne.symm hne)]
      · simp
    have hδg : ∀ x, act B δ x = (B.coeff x : ℝ) := by
      intro x; unfold act conv
      rw [Finsupp.sum_eq_single x]
      · simp [δ]
      · intro b _ hne; simp [δ, sub_eq_zero.not.mpr (Ne.symm hne)]
      · simp
    have hsf : Summable (fun v => (act A δ v) ^ 2) := by
      simp_rw [hδf]
      apply summable_of_ne_finset_zero (s := A.coeff.support)
      intro v hv; simp [Finsupp.notMem_support_iff.mp hv]
    have hsg : Summable (fun v => (act B δ v) ^ 2) := by
      simp_rw [hδg]
      apply summable_of_ne_finset_zero (s := B.coeff.support)
      intro v hv; simp [Finsupp.notMem_support_iff.mp hv]
    have heq := hexact δ (ite_eq_left rfl) (fun i hi => ite_eq_right hi.ne) hsf hsg
    simp_rw [hδf, hδg] at heq
    let S0 : Finset (Index (n + 1)) :=
      (A.coeff.support ∪ B.coeff.support).filter (fun w => toRat w ∈ V)
    let Sfin : Finset {w : Index (n + 1) // toRat w ∈ V} :=
      S0.attach.map
        ⟨fun (x : {w // w ∈ S0}) => ⟨x.1, (mem_filter.mp x.2).2⟩,
         fun a b h => Subtype.ext (congrArg (fun z : {w : Index (n + 1) // toRat w ∈ V} => z.1) h)⟩
    have htsum : (∑' v : {w : Index (n + 1) // toRat w ∈ V},
        ((A.coeff (m₀ - v.1) : ℝ) * (B.coeff v.1 : ℝ) - (B.coeff (m₀ - v.1) : ℝ) * (A.coeff v.1 : ℝ))) =
        ((∑ v ∈ Sfin, (A.coeff (m₀ - v.1) * B.coeff v.1 - B.coeff (m₀ - v.1) * A.coeff v.1) : ℤ) : ℝ) := by
      rw [tsum_eq_sum (s := Sfin)]
      · push_cast; rfl
      · intro v hv
        have hnotA : v.1 ∉ A.coeff.support := fun hA' => hv (by
          simp only [Sfin, Finset.mem_map, mem_attach, true_and, Subtype.exists]
          exact ⟨v.1, mem_filter.mpr ⟨mem_union_left _ hA', v.2⟩, rfl⟩)
        have hnotB : v.1 ∉ B.coeff.support := fun hB' => hv (by
          simp only [Sfin, Finset.mem_map, mem_attach, true_and, Subtype.exists]
          exact ⟨v.1, mem_filter.mpr ⟨mem_union_right _ hB', v.2⟩, rfl⟩)
        rw [Finsupp.notMem_support_iff.mp hnotA, Finsupp.notMem_support_iff.mp hnotB]
        simp
    refine ⟨∑ v ∈ Sfin, (A.coeff (m₀ - v.1) * B.coeff v.1 - B.coeff (m₀ - v.1) * A.coeff v.1), ?_, ?_⟩
    · intro hz
      have h0 : ((B.coeff 0 : ℝ) ^ 2) * ((quotLayer A B k).coeff m₀ : ℝ) = 0 := by
        rw [← heq, htsum, hz, Int.cast_zero]
      have hB0r : (B.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast hB0
      have hRm₀ : ((quotLayer A B k).coeff m₀ : ℝ) ≠ 0 := by
        have := Finsupp.mem_support_iff.mp hm₀_supp
        exact_mod_cast this
      exact mul_ne_zero (pow_ne_zero 2 hB0r) hRm₀ h0
    · rw [← htsum, heq]
  refine ⟨m₀, hm₀_span, hm₀_notV, fun h h0 hn hf hg => ?_⟩
  rw [hexact h h0 hn hf hg]
  obtain ⟨z, hz, heqz⟩ := hint
  rw [← heqz]
  exact_mod_cast Int.one_le_abs hz

/-- Energy-dimension induction for normalized positive-grade coprime pairs. -/
theorem dimension_bound_graded {A B : Laurent (Index (n + 1))}
    (hcop : IsRelPrime A B) (hA0 : A.coeff 0 ≠ 0) (hB0 : B.coeff 0 ≠ 0)
    (hA : ∀ v ∈ A.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (hB : ∀ v ∈ B.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0))
    (h : Index (n + 1) → ℝ) (h0 : h 0 = 1) (hn : ∀ i < 0, h i = 0)
    (hf : Summable (fun v => (act A h v) ^ 2)) (hg : Summable (fun v => (act B h v) ^ 2)) :
    4 + 2 * (jointDim A B : ℝ) ≤
      ((∑' v, (act A h v) ^ 2) + (∑' v, (act B h v) ^ 2)) ^ 2 := by
  classical
  set f := act A h
  set g := act B h
  set W : Submodule ℚ (Fin (n + 1) → ℚ) := diffSpace A ⊔ diffSpace B
  let energyV (V : Submodule ℚ (Fin (n + 1) → ℚ)) : ℝ :=
    ∑' v : {w : Index (n + 1) // toRat w ∈ V}, ((f v.1) ^ 2 + (g v.1) ^ 2)
  have hsumE : Summable (fun v => (f v) ^ 2 + (g v) ^ 2) := hf.add hg
  have hchain : ∀ j ≤ jointDim A B,
      ∃ V : Submodule ℚ (Fin (n + 1) → ℚ), V ≤ W ∧ Module.finrank ℚ V = j ∧
        (4 + 2 * (j : ℝ)) ≤ (energyV V) ^ 2 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨⊥, bot_le, finrank_bot ℚ _, ?_⟩
      have h0V : toRat (0 : Index (n + 1)) ∈ (⊥ : Submodule ℚ (Fin (n + 1) → ℚ)) := by
        change toRatHom 0 = 0; exact map_zero _
      have hf0 : f 0 = (A.coeff 0 : ℝ) := by
        unfold f act conv
        rw [Finsupp.sum_eq_single 0]
        · simp [h0]
        · intro w hw hne
          have hgw := hA w (Finsupp.mem_support_iff.mpr hw)
          have hwpos : (0 : Index (n + 1)) < w := by
            by_cases hg0' : grade w = 0
            · exact (hne (hgw.2 hg0')).elim
            · exact ⟨0, fun i hi => (Fin.not_lt_zero i hi).elim, by change 0 < grade w; omega⟩
          rw [hn (0 - w) (by simpa using hwpos), mul_zero]
        · simp
      have hg0 : g 0 = (B.coeff 0 : ℝ) := by
        unfold g act conv
        rw [Finsupp.sum_eq_single 0]
        · simp [h0]
        · intro w hw hne
          have hgw := hB w (Finsupp.mem_support_iff.mpr hw)
          have hwpos : (0 : Index (n + 1)) < w := by
            by_cases hg0' : grade w = 0
            · exact (hne (hgw.2 hg0')).elim
            · exact ⟨0, fun i hi => (Fin.not_lt_zero i hi).elim, by change 0 < grade w; omega⟩
          rw [hn (0 - w) (by simpa using hwpos), mul_zero]
        · simp
      have hge2 : (2 : ℝ) ≤ energyV ⊥ := by
        have hle : (f 0) ^ 2 + (g 0) ^ 2 ≤ energyV ⊥ :=
          (hsumE.subtype (fun w => toRat w ∈ (⊥ : Submodule ℚ (Fin (n + 1) → ℚ)))).le_tsum
            ⟨0, h0V⟩ (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        have ha1 : (1 : ℝ) ≤ (f 0) ^ 2 := by
          rw [hf0]
          have : (1 : ℝ) ≤ |(A.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hA0
          nlinarith [sq_abs (A.coeff 0 : ℝ)]
        have hb1 : (1 : ℝ) ≤ (g 0) ^ 2 := by
          rw [hg0]
          have : (1 : ℝ) ≤ |(B.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hB0
          nlinarith [sq_abs (B.coeff 0 : ℝ)]
        linarith
      simp only [Nat.cast_zero, mul_zero, add_zero]
      nlinarith
    | succ j' ih =>
      obtain ⟨V, hVW, hrankV, hEV⟩ := ih (Nat.le_of_succ_le hj)
      have hnot : ¬(W ≤ V) := by
        intro hWV
        have hle := Submodule.finrank_mono hWV
        change jointDim A B ≤ Module.finrank ℚ V at hle
        omega
      obtain ⟨m₀, hm₀W, hm₀V, hlead⟩ := leading_step hcop hA0 hB0 hA hB V hnot
      let V' := V ⊔ Submodule.span ℚ {toRat m₀}
      have hV'W : V' ≤ W := sup_le hVW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm₀W))
      have hrankV' : Module.finrank ℚ V' = j' + 1 := by
        have hinf : V ⊓ Submodule.span ℚ {toRat m₀} = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          rcases hx with ⟨hxV, hxS⟩
          change x ∈ Submodule.span ℚ {toRat m₀} at hxS
          rw [Submodule.mem_span_singleton] at hxS
          obtain ⟨c, rfl⟩ := hxS
          by_cases hc : c = 0
          · simp [hc]
          · exfalso; apply hm₀V
            have := V.smul_mem c⁻¹ hxV
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℚ {toRat m₀})
        have hbot : Module.finrank ℚ (V ⊓ Submodule.span ℚ {toRat m₀} : Submodule ℚ (Fin (n + 1) → ℚ)) = 0 := by
          rw [hinf]; exact finrank_bot ℚ _
        have hspan1 : Module.finrank ℚ (Submodule.span ℚ {toRat m₀}) = 1 :=
          finrank_span_singleton (fun hz => hm₀V (hz ▸ Submodule.zero_mem V))
        change Module.finrank ℚ (V ⊔ Submodule.span ℚ {toRat m₀} : Submodule ℚ (Fin (n + 1) → ℚ)) = j' + 1
        omega
      have hstep1 := hlead h h0 hn hf hg
      have hdiff_ge : (∑' v : {w : Index (n + 1) // toRat w ∈ V},
          ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2)) ≤ energyV V' - energyV V := by
        let emb : {w : Index (n + 1) // toRat w ∈ V} ↪ {w : Index (n + 1) // toRat w ∈ V'} :=
          ⟨fun v => ⟨m₀ - v.1, by
            change toRatHom (m₀ - v.1) ∈ V'; rw [map_sub]
            exact Submodule.sub_mem V' (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              (Submodule.mem_sup_left v.2)⟩,
           fun a b heq => Subtype.ext (sub_right_injective
             (congrArg (fun z : {w : Index (n + 1) // toRat w ∈ V'} => z.1) heq))⟩
        let embV : {w : Index (n + 1) // toRat w ∈ V} ↪ {w : Index (n + 1) // toRat w ∈ V'} :=
          ⟨fun v => ⟨v.1, Submodule.mem_sup_left v.2⟩,
           fun a b heq => Subtype.ext
             (congrArg (fun z : {w : Index (n + 1) // toRat w ∈ V'} => z.1) heq)⟩
        have hdisj : Disjoint (Set.range embV) (Set.range emb) := by
          rw [Set.disjoint_iff]
          rintro x ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
          have heq : v₁.1 = m₀ - v₂.1 := congrArg Subtype.val (hv₁.trans hv₂.symm)
          apply hm₀V
          have : m₀ = v₁.1 + v₂.1 := by rw [heq]; abel
          rw [this]; change toRatHom (v₁.1 + v₂.1) ∈ V; rw [map_add]
          exact Submodule.add_mem V v₁.2 v₂.2
        let G (x : {w : Index (n + 1) // toRat w ∈ V'}) : ℝ := (f x.1) ^ 2 + (g x.1) ^ 2
        have hG : Summable G := hsumE.subtype _
        let H₁ (x : {w : Index (n + 1) // toRat w ∈ V'}) : ℝ := if x ∈ Set.range embV then G x else 0
        let H₂ (x : {w : Index (n + 1) // toRat w ∈ V'}) : ℝ := if x ∈ Set.range emb then G x else 0
        have hH₁ : Summable H₁ := Summable.of_nonneg_of_le
          (fun x => by dsimp only [H₁]; split_ifs <;> positivity)
          (fun x => by dsimp only [H₁]; split_ifs <;> [exact le_rfl; positivity]) hG
        have hH₂ : Summable H₂ := Summable.of_nonneg_of_le
          (fun x => by dsimp only [H₂]; split_ifs <;> positivity)
          (fun x => by dsimp only [H₂]; split_ifs <;> [exact le_rfl; positivity]) hG
        have he1 : energyV V = ∑' x, H₁ x := by
          have h1 : (∑' x, H₁ x) = ∑' x : Set.range embV, G x.1 := by
            have hind : H₁ = (Set.range embV).indicator G := by
              funext x; simp [H₁, Set.indicator_apply]
            rw [hind]
            exact (_root_.tsum_subtype (Set.range embV) G).symm
          rw [h1, tsum_range G embV.injective]
          rfl
        have he2 : (∑' v : {w : Index (n + 1) // toRat w ∈ V},
            ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2)) = ∑' x, H₂ x := by
          have h2 : (∑' x, H₂ x) = ∑' x : Set.range emb, G x.1 := by
            have hind : H₂ = (Set.range emb).indicator G := by
              funext x; simp [H₂, Set.indicator_apply]
            rw [hind]
            exact (_root_.tsum_subtype (Set.range emb) G).symm
          rw [h2, tsum_range G emb.injective]
          rfl
        have hsum_le : energyV V + (∑' v : {w : Index (n + 1) // toRat w ∈ V},
            ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2)) ≤ energyV V' := by
          rw [he1, he2, ← Summable.tsum_add hH₁ hH₂]
          apply Summable.tsum_le_tsum _ (hH₁.add hH₂) hG
          intro x
          dsimp only [H₁, H₂]
          by_cases hx1 : x ∈ Set.range embV
          · have hx2 : x ∉ Set.range emb := Set.disjoint_left.mp hdisj hx1
            rw [ite_eq_left hx1, ite_eq_right hx2, add_zero]
          · rw [ite_eq_right hx1, zero_add]
            split_ifs
            · exact le_rfl
            · positivity
        linarith
      have hCS : (∑' v : {w : Index (n + 1) // toRat w ∈ V},
          (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1)) ^ 2 ≤
          (∑' v : {w : Index (n + 1) // toRat w ∈ V}, ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2)) *
          energyV V := by
        set A_sum := ∑' v : {w : Index (n + 1) // toRat w ∈ V}, ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2)
        set B_sum := energyV V
        set C_sum := ∑' v : {w : Index (n + 1) // toRat w ∈ V}, (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1)
        have hS_A : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
            (f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2) :=
          (((Equiv.subLeft m₀).summable_iff.mpr hf).add ((Equiv.subLeft m₀).summable_iff.mpr hg)).subtype _
        have hS_B : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
            (f v.1) ^ 2 + (g v.1) ^ 2) := hsumE.subtype _
        have hS_C : Summable (fun v : {w : Index (n + 1) // toRat w ∈ V} =>
            f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1) := by
          apply Summable.of_norm_bounded (g := fun v : {w : Index (n + 1) // toRat w ∈ V} =>
            ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2) + ((f v.1) ^ 2 + (g v.1) ^ 2)) (hS_A.add hS_B)
          intro v
          rw [Real.norm_eq_abs]
          have h1 : |f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1| ≤
              |f (m₀ - v.1)| * |g v.1| + |g (m₀ - v.1)| * |f v.1| := by
            calc
              _ ≤ |f (m₀ - v.1) * g v.1| + |g (m₀ - v.1) * f v.1| := abs_sub _ _
              _ = _ := by rw [abs_mul, abs_mul]
          nlinarith [sq_nonneg (|f (m₀ - v.1)| - |g v.1|), sq_nonneg (|g (m₀ - v.1)| - |f v.1|),
            sq_abs (f (m₀ - v.1)), sq_abs (g (m₀ - v.1)), sq_abs (f v.1), sq_abs (g v.1)]
        have hquad : ∀ t : ℝ, 0 ≤ A_sum * t ^ 2 - 2 * C_sum * t + B_sum := by
          intro t
          have hnonneg : ∀ v : {w : Index (n + 1) // toRat w ∈ V},
              0 ≤ t ^ 2 * ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2) -
                  2 * t * (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1) +
                  ((f v.1) ^ 2 + (g v.1) ^ 2) := by
            intro v
            have : t ^ 2 * ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2) -
                2 * t * (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1) +
                ((f v.1) ^ 2 + (g v.1) ^ 2) =
                (t * f (m₀ - v.1) - g v.1) ^ 2 + (t * g (m₀ - v.1) + f v.1) ^ 2 := by ring
            rw [this]; positivity
          have hts : 0 ≤ ∑' v : {w : Index (n + 1) // toRat w ∈ V},
              (t ^ 2 * ((f (m₀ - v.1)) ^ 2 + (g (m₀ - v.1)) ^ 2) -
                2 * t * (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1) +
                ((f v.1) ^ 2 + (g v.1) ^ 2)) := tsum_nonneg hnonneg
          rw [Summable.tsum_add ((hS_A.mul_left (t ^ 2)).sub (hS_C.mul_left (2 * t))) hS_B,
            Summable.tsum_sub (hS_A.mul_left (t ^ 2)) (hS_C.mul_left (2 * t)),
            tsum_mul_left, tsum_mul_left] at hts
          linarith
        have hA0' : 0 ≤ A_sum := tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hB0' : 0 ≤ B_sum := tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        by_cases hAz : A_sum = 0
        · have hC0 : C_sum = 0 := by
            by_contra hne
            have := hquad ((B_sum + 1) / (2 * C_sum))
            rw [hAz, zero_mul, zero_sub] at this
            have hmul : 2 * C_sum * ((B_sum + 1) / (2 * C_sum)) = B_sum + 1 := by field_simp
            linarith
          rw [hC0, hAz]; norm_num
        · have hAp : 0 < A_sum := lt_of_le_of_ne hA0' (Ne.symm hAz)
          have hq := hquad (C_sum / A_sum)
          have hsimp : A_sum * (C_sum / A_sum) ^ 2 - 2 * C_sum * (C_sum / A_sum) + B_sum =
              B_sum - C_sum ^ 2 / A_sum := by field_simp; ring
          rw [hsimp] at hq
          have : C_sum ^ 2 / A_sum ≤ B_sum := by linarith
          linarith [(div_le_iff₀ hAp).mp this]
      have h1le : (1 : ℝ) ≤ (energyV V' - energyV V) * energyV V := by
        have hsq1 : (1 : ℝ) ≤ (∑' v : {w : Index (n + 1) // toRat w ∈ V},
            (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1)) ^ 2 := by
          nlinarith [sq_abs (∑' v : {w : Index (n + 1) // toRat w ∈ V},
            (f (m₀ - v.1) * g v.1 - g (m₀ - v.1) * f v.1))]
        have hEpos : 0 ≤ energyV V := tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        exact (hsq1.trans hCS).trans (mul_le_mul_of_nonneg_right hdiff_ge hEpos)
      refine ⟨V', hV'W, hrankV', ?_⟩
      have hEpos : 0 ≤ energyV V := tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hdiff_nn : 0 ≤ energyV V' - energyV V :=
        (tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hdiff_ge
      push_cast
      nlinarith [sq_nonneg (energyV V' - energyV V)]
  obtain ⟨V, _, _, hEV⟩ := hchain (jointDim A B) le_rfl
  have hle_tot : energyV V ≤ (∑' v, (f v) ^ 2) + (∑' v, (g v) ^ 2) := by
    rw [← Summable.tsum_add hf hg]
    exact (hsumE.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => le_rfl) hsumE
  have hE0 : 0 ≤ energyV V := tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

end GradedDim

theorem torusEval_invert {s : ℕ} (P : Laurent (Index s)) (x : Torus s) :
    torusEval (FirstLimit.Sparse.invert P) x = conj (torusEval P x) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [FirstLimit.Sparse.invert, torusEval]
  | add p q hp hq =>
    rw [map_add]
    have hadd : ∀ (U V : Laurent (Index s)), torusEval (U + V) x = torusEval U x + torusEval V x := by
      intro U V; rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_add]
    rw [hadd, hadd, map_add, hp, hq]
  | single m r =>
    have hsing : ∀ (v : Index s) (a : ℤ), torusEval (AddMonoidAlgebra.single v a) x = (a : ℂ) * charF v x := by
      intro v a; rw [← evalHom_apply, evalHom, AddMonoidAlgebra.lift_single]; simp
    have hinv : FirstLimit.Sparse.invert (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (-m) r :=
      AddMonoidAlgebra.mapDomain_single
    rw [hinv, hsing, hsing, map_mul, map_intCast, char_neg]

theorem le_of_exp_eps {a b : ℝ} (h : ∀ ε > 0, a ≤ 4 * exp (4 * (b + ε))) :
    a ≤ 4 * exp (4 * b) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hpos : 0 < 4 * exp (4 * b) := by positivity
  let ε : ℝ := log (1 + δ / (4 * exp (4 * b))) / 4
  have hε : 0 < ε := by
    apply div_pos _ (by norm_num)
    exact Real.log_pos (by have : 0 < δ / (4 * exp (4 * b)) := div_pos hδ hpos; linarith)
  have hle := h ε hε
  have heq : 4 * exp (4 * (b + ε)) = 4 * exp (4 * b) + δ := by
    have h1 : 4 * (b + ε) = 4 * b + log (1 + δ / (4 * exp (4 * b))) := by
      dsimp only [ε]; ring
    rw [h1, Real.exp_add, Real.exp_log (by have : 0 < δ / (4 * exp (4 * b)) := div_pos hδ hpos; linarith)]
    field_simp
  linarith

/-- Draft 26, Theorem `th:rank`: for coprime nonzero `A, B`, `r ≤ 2 * (exp (4 * H(A,B)) - 1)`. -/
theorem dimension_bound {s : ℕ} {A B : Laurent (Index s)}
    (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsRelPrime A B) :
    (jointDim A B : ℝ) ≤ 2 * (exp (4 * height A B) - 1) := by
  cases s with
  | zero =>
    have hdim0 : jointDim A B = 0 := by
      unfold jointDim
      exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    rw [hdim0, Nat.cast_zero]
    have hh : 0 ≤ height A B := by
      have h1 : 0 ≤ logMeasure A := log_nonnegative hA
      have h2 : logMeasure A ≤ height A B := by
        apply integral_mono_ae (log_integrable hA).1 (joint_integrable hA B)
        filter_upwards [(log_integrable hA).2] with x hx
        have hpos := lt_of_le_of_ne (norm_nonneg (torusEval A x)) (Ne.symm hx)
        exact log_le_log hpos (le_max_left _ _)
      linarith
    have := Real.one_le_exp (show 0 ≤ 4 * height A B by linarith)
    linarith
  | succ n =>
    have hAne : A.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h => hA (AddMonoidAlgebra.ext (by rw [h, AddMonoidAlgebra.coeff_zero])))
    have hBne : B.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h => hB (AddMonoidAlgebra.ext (by rw [h, AddMonoidAlgebra.coeff_zero])))
    let mA := A.coeff.support.min' hAne
    let mB := B.coeff.support.min' hBne
    let A₁ := shiftPoly (-mA) A
    let B₁ := shiftPoly (-mB) B
    have hA₁0 : A₁.coeff 0 ≠ 0 := by
      rw [shiftPoly_coeff, zero_sub, neg_neg]
      exact Finsupp.mem_support_iff.mp (min'_mem _ hAne)
    have hB₁0 : B₁.coeff 0 ≠ 0 := by
      rw [shiftPoly_coeff, zero_sub, neg_neg]
      exact Finsupp.mem_support_iff.mp (min'_mem _ hBne)
    have hA₁_nn : ∀ v ∈ A₁.coeff.support, (0 : Index (n + 1)) ≤ v := by
      intro v hv
      rw [shiftPoly_support, mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have hle := min'_le _ u hu
      simpa [neg_add_eq_sub] using sub_nonneg.mpr hle
    have hB₁_nn : ∀ v ∈ B₁.coeff.support, (0 : Index (n + 1)) ≤ v := by
      intro v hv
      rw [shiftPoly_support, mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have hle := min'_le _ u hu
      simpa [neg_add_eq_sub] using sub_nonneg.mpr hle
    let S := A₁.coeff.support ∪ B₁.coeff.support
    have hSne : S.Nonempty := ⟨0, mem_union_left _ (Finsupp.mem_support_iff.mpr hA₁0)⟩
    let coordMax (v : Index (n + 1)) : ℤ :=
      (univ : Finset (Fin (n + 1))).sup' univ_nonempty (fun i => |ofLex v i|)
    let M : ℤ := 1 + S.sup' hSne coordMax
    have hM1 : 1 ≤ M := by
      have h00 : (0 : ℤ) ≤ coordMax (0 : Index (n + 1)) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (f := fun i => |ofLex (0 : Index (n + 1)) i|) (mem_univ 0))
      have h0 : (0 : ℤ) ≤ S.sup' hSne coordMax :=
        le_trans h00 (Finset.le_sup' (f := coordMax) (mem_union_left _ (Finsupp.mem_support_iff.mpr hA₁0)))
      omega
    have hMb : ∀ v ∈ S, ∀ i : Fin (n + 1), |ofLex v i| < M := by
      intro v hv i
      have h1 : |ofLex v i| ≤ coordMax v := Finset.le_sup' (f := fun j => |ofLex v j|) (mem_univ i)
      have h2 : coordMax v ≤ S.sup' hSne coordMax := Finset.le_sup' (f := coordMax) hv
      omega
    let e := gradeEquiv n (2 * M + 1)
    let A₂ := mapLaurent e A₁
    let B₂ := mapLaurent e B₁
    have hA₂0 : A₂.coeff 0 ≠ 0 := by
      have := mapLaurent_coeff e A₁ 0
      rw [map_zero] at this; rw [this]; exact hA₁0
    have hB₂0 : B₂.coeff 0 ≠ 0 := by
      have := mapLaurent_coeff e B₁ 0
      rw [map_zero] at this; rw [this]; exact hB₁0
    have hA₂_ne : A₂ ≠ 0 := fun hz => hA₂0 (by rw [hz]; rfl)
    have hA₂_gr : ∀ v ∈ A₂.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0) := by
      intro v hv
      have hu : e.symm v ∈ A₁.coeff.support := by
        rw [Finsupp.mem_support_iff] at hv ⊢
        rwa [← mapLaurent_coeff e A₁ (e.symm v), AddEquiv.apply_symm_apply]
      by_cases hz : e.symm v = 0
      · have hv0 : v = 0 := by rw [← AddEquiv.apply_symm_apply e v, hz, map_zero]
        subst hv0; exact ⟨le_rfl, fun _ => rfl⟩
      · have hpos : 0 < e.symm v := lt_of_le_of_ne (hA₁_nn _ hu) (Ne.symm hz)
        have hgp := gradeEquiv_pos hM1 hpos (hMb _ (mem_union_left _ hu))
        rw [show gradeEquiv n (2 * M + 1) (e.symm v) = v from AddEquiv.apply_symm_apply e v] at hgp
        exact ⟨le_of_lt hgp, fun h0 => (ne_of_gt hgp h0).elim⟩
    have hB₂_gr : ∀ v ∈ B₂.coeff.support, 0 ≤ grade v ∧ (grade v = 0 → v = 0) := by
      intro v hv
      have hu : e.symm v ∈ B₁.coeff.support := by
        rw [Finsupp.mem_support_iff] at hv ⊢
        rwa [← mapLaurent_coeff e B₁ (e.symm v), AddEquiv.apply_symm_apply]
      by_cases hz : e.symm v = 0
      · have hv0 : v = 0 := by rw [← AddEquiv.apply_symm_apply e v, hz, map_zero]
        subst hv0; exact ⟨le_rfl, fun _ => rfl⟩
      · have hpos : 0 < e.symm v := lt_of_le_of_ne (hB₁_nn _ hu) (Ne.symm hz)
        have hgp := gradeEquiv_pos hM1 hpos (hMb _ (mem_union_right _ hu))
        rw [show gradeEquiv n (2 * M + 1) (e.symm v) = v from AddEquiv.apply_symm_apply e v] at hgp
        exact ⟨le_of_lt hgp, fun h0 => (ne_of_gt hgp h0).elim⟩
    have hcop₂ : IsRelPrime A₂ B₂ := mapLaurent_coprime e (shiftPoly_coprime hcop (-mA) (-mB))
    have hdim_eq : jointDim A₂ B₂ = jointDim A B := by
      rw [mapLaurent_jointDim]
      unfold jointDim
      rw [shiftPoly_diffSpace, shiftPoly_diffSpace]
    have hh_eq : height A₂ B₂ = height A B := by
      rw [mapLaurent_height, shiftPoly_height]
    have hbound_eps : ∀ ε > 0, (4 : ℝ) + 2 * (jointDim A B : ℝ) ≤ 4 * exp (4 * (height A B + ε)) := by
      intro ε hε
      obtain ⟨h, h0, hn, hf, hg, he⟩ := multiplier_energy_eps (P := A₂) (Q := B₂) hA₂_ne hε
      have hdim := dimension_bound_graded hcop₂ hA₂0 hB₂0 hA₂_gr hB₂_gr h h0 hn hf hg
      rw [hdim_eq] at hdim
      rw [hh_eq] at he
      have hnn : 0 ≤ (∑' v, (act A₂ h v) ^ 2) + (∑' v, (act B₂ h v) ^ 2) :=
        add_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
      have hsq : ((∑' v, (act A₂ h v) ^ 2) + (∑' v, (act B₂ h v) ^ 2)) ^ 2 ≤
          (2 * exp (2 * (height A B + ε))) ^ 2 := by nlinarith
      have hcalc : (2 * exp (2 * (height A B + ε))) ^ 2 = 4 * exp (4 * (height A B + ε)) := by
        rw [mul_pow, ← exp_natCast_mul]
        norm_num; ring_nf
      linarith
    have hbound : (4 : ℝ) + 2 * (jointDim A B : ℝ) ≤ 4 * exp (4 * height A B) :=
      le_of_exp_eps hbound_eps
    linarith

/-- Draft 26, eq. (eq:boyd): for `P` coprime to `invert P`, `M(P)^4 ≥ 1 + dim(P)/2`. -/
theorem boyd_dimension {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P)) :
    1 + (newtonDim P : ℝ) / 2 ≤ exp (4 * logMeasure P) := by
  have hPi : FirstLimit.Sparse.invert P ≠ 0 := fun hz => hP (by
    rw [← FirstLimit.Sparse.invert_twice P, hz, map_zero])
  have hh : height P (FirstLimit.Sparse.invert P) = logMeasure P := by
    unfold height joint logMeasure
    congr 1; funext x
    rw [torusEval_invert, Complex.norm_conj, max_self]
  have hdim_le : newtonDim P ≤ jointDim P (FirstLimit.Sparse.invert P) :=
    Submodule.finrank_mono le_sup_left
  have hdb := dimension_bound hP hPi hcop
  rw [hh] at hdb
  have hcast : (newtonDim P : ℝ) ≤ (jointDim P (FirstLimit.Sparse.invert P) : ℝ) := by exact_mod_cast hdim_le
  linarith

end Manuscript.D26
