module

public import Boyd.Sparse.PowerSeries

@[expose] public section

open PowerSeries Finset Filter Real Topology
open scoped Polynomial PowerSeries
noncomputable section
namespace Manuscript.D23

theorem first_coeff (F : ℤ⟦X⟧) {g : ℂ⟦X⟧} (h0 : coeff 0 g = 1) :
    (coeff F.order.toNat (castZ F*g)).re = ((coeff F.order.toNat F:ℤ):ℝ) := by
  let n := F.order.toNat
  rw [coeff_mul, sum_eq_single_of_mem (n,0) (Finset.mem_antidiagonal.mpr (by simp [n]))]
  · rw [coeff_map,h0,mul_one]
    simp [n]
  · rintro ⟨a,b⟩ hab hne
    have h := Finset.mem_antidiagonal.mp hab
    change a+b = n at h
    have ha : a < n := by
      by_contra! h'
      exact hne (Prod.ext (show a=n by omega) (show b=0 by omega))
    rw [coeff_map,coeff_of_lt_order_toNat a ha,map_zero,zero_mul]

theorem joined (F : ℤ⟦X⟧) {f g : ℂ⟦X⟧} (hfg : f = castZ F*g)
    {A B : ℤ →₀ ℤ} {d : ℤ} (ha : shiftOK A d) (hb : shiftOK B d) (n : ℕ) :
    (coeff n (castZ ((shiftPoly A d:ℤ⟦X⟧) * F + shiftPoly B d) * g)).re =
    (conv A (coeffSeq f) + conv B (coeffSeq g)) ((n:ℤ)-d) := by
  rw [hfg, map_add castZ,map_mul castZ,add_mul,mul_assoc,map_add,Complex.add_re,
    cast_shift ha,cast_shift hb]
  rfl

theorem below_shift {A : ℤ →₀ ℤ} {d t : ℤ} (ha : shiftOK A d)
    (ht : t+d < 0) (f : ℂ⟦X⟧) : conv A (coeffSeq f) t = 0 := by
  refine sum_eq_zero (s:=A.support) ?_
  intro i hi
  have := ha i hi
  simp only [coeffSeq,ite_eq_right (by omega : ¬0 ≤ t-i),mul_zero]

theorem joint_zero (F : ℤ⟦X⟧) {f g : ℂ⟦X⟧} (hfg : f = castZ F*g)
    {A B : ℤ →₀ ℤ} {d : ℤ} (ha : shiftOK A d) (hb : shiftOK B d)
    (h0 : coeff 0 g = 1) :
    conv A (coeffSeq f) + conv B (coeffSeq g) = 0 ↔
      (shiftPoly A d:ℤ⟦X⟧) * F + shiftPoly B d = 0 := by
  let L := (shiftPoly A d:ℤ⟦X⟧) * F + shiftPoly B d
  constructor
  · intro hc
    by_contra hn
    have h := joined F hfg ha hb L.order.toNat
    change (coeff L.order.toNat (castZ L*g)).re = _ at h
    rw [first_coeff L h0,hc,Pi.zero_apply] at h
    exact coeff_order hn (by exact_mod_cast h : coeff L.order.toNat L = 0)
  · intro h
    funext t
    by_cases ht : t+d < 0
    · simp only [Pi.add_apply,below_shift ha ht,below_shift hb ht,add_zero,Pi.zero_apply]
    have hh := joined F hfg ha hb (t+d).toNat
    rw [h,map_zero,zero_mul,map_zero,Complex.zero_re,show ((t+d).toNat:ℤ)-d=t by omega] at hh
    exact hh.symm

theorem conv_decay {Γ : Type*} [AddCommGroup Γ] (A : Γ →₀ ℤ) (f : Γ → ℝ)
    (hs : Summable (fun x => f x ^ 2)) : Tendsto (conv A f) cofinite (𝓝 0) := by
  have hf : Tendsto f cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,sqrt_sq_eq_abs,sqrt_zero]
      using (continuous_sqrt.tendsto 0).comp hs.tendsto_cofinite_zero
  have hi (i : Γ) (_ : i ∈ A.support) : Tendsto (fun t => (A i:ℝ)*f (t-i)) cofinite (𝓝 0) := by
    have ht : Function.Injective (fun t : Γ => t-i) := fun _ _ h => sub_left_inj.mp h
    simpa only [Function.comp_def,mul_zero] using (hf.comp ht.tendsto_cofinite).const_mul (A i:ℝ)
  unfold conv Finsupp.sum
  simpa only [sum_const_zero] using tendsto_finsetSum A.support hi

theorem quotient_separation (F : ℤ⟦X⟧) {f g : ℂ⟦X⟧} (hf : H2 f) (hg : H2 g)
    (hfg : f = castZ F*g) (h0 : coeff 0 g = 1) : Separated (coeffSeq f) (coeffSeq g) := by
  intro A B
  obtain ⟨d,ha,hb⟩ := clear_pair A B
  by_cases h : (shiftPoly A d:ℤ⟦X⟧)*F + shiftPoly B d = 0
  · exact Or.inl ((joint_zero F hfg ha hb h0).mpr h)
  right
  let L := (shiftPoly A d:ℤ⟦X⟧)*F + shiftPoly B d
  have hdec := ((conv_decay A _ (real_seq hf).1).add (conv_decay B _ (real_seq hg).1)).abs
  apply le_trans _ (le_ciSup hdec.bddAbove_range_of_cofinite ((L.order.toNat:ℤ)-d))
  change 1 ≤ |(conv A (coeffSeq f)+conv B (coeffSeq g)) ((L.order.toNat:ℤ)-d)|
  rw [← joined F hfg ha hb]
  change 1 ≤ |(coeff L.order.toNat (castZ L*g)).re|
  rw [first_coeff L h0]
  exact_mod_cast Int.one_le_abs (coeff_order h)

end Manuscript.D23
