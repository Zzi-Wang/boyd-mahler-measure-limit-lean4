module

public import Boyd.Sparse.FirstCoefficient
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

@[expose] public section

open Finset Real Filter Topology
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex, line 132. The least index is taken in finite
support, without assuming that the order on the group is well-founded. -/
variable {Γ : Type*} [AddCommGroup Γ]
abbrev Laurent (Γ : Type*) := AddMonoidAlgebra ℤ Γ
def act (P : Laurent Γ) (h : Γ → ℝ) := conv P.coeff h

theorem act_add (P Q : Laurent Γ) (h : Γ → ℝ) : act (P+Q) h = act P h + act Q h := by
  classical
  funext x
  simp only [act,conv,AddMonoidAlgebra.coeff_add,Pi.add_apply]
  exact Finsupp.sum_add_index (by simp) (by simp [add_mul])

theorem act_single (i : Γ) (a : ℤ) (h : Γ → ℝ) (x : Γ) :
    act (AddMonoidAlgebra.single i a) h x = (a:ℝ) * h (x-i) := by
  rw [act,conv,AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

theorem act_zero (h : Γ → ℝ) : act 0 h = 0 := by
  funext x
  simp [act,conv]

theorem act_mul (A P : Laurent Γ) (h : Γ → ℝ) :
    act (A*P) h = act A (act P h) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul,act_zero,act_zero]
  | add x y hx hy => rw [add_mul,act_add,act_add,hx,hy]
  | single i a =>
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => funext x;rw [mul_zero,act_zero,act_single];simp
    | add x y hx hy =>
      rw [mul_add,act_add,act_add,hx,hy]
      funext u
      simp only [Pi.add_apply,act_single,mul_add]
    | single j b =>
      funext x
      rw [AddMonoidAlgebra.single_mul_single,act_single,act_single,act_single,
        Int.cast_mul,mul_assoc,sub_add_eq_sub_sub]

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem least_preserved {P : Laurent Γ} (hp : P ≠ 0) (h : Γ → ℝ)
    (h0 : h 0 = 1) (hn : ∀ x < 0, h x = 0) :
    ∃ n, 1 ≤ |act P h n| := by
  have hne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun he => hp (AddMonoidAlgebra.ext (by rw [he,AddMonoidAlgebra.coeff_zero])))
  let n := P.coeff.support.min' hne
  have hm : n ∈ P.coeff.support := min'_mem _ _
  refine ⟨n,?_⟩
  have he : act P h n = (P.coeff n:ℝ) := by
    unfold act conv
    rw [Finsupp.sum_eq_single n,sub_self,h0,mul_one]
    · intro b hb hne'
      have hle : n ≤ b := min'_le _ _ (Finsupp.mem_support_iff.mpr hb)
      rw [hn _ (sub_neg.mpr (lt_of_le_of_ne hle (Ne.symm hne'))),mul_zero]
    · simp
  rw [he]
  exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hm)

theorem product_separation (P Q : Laurent Γ) (h : Γ → ℝ)
    (h0 : h 0 = 1) (hn : ∀ x < 0, h x = 0)
    (hf : Summable (fun i => act P h i ^ 2)) (hg : Summable (fun i => act Q h i ^ 2)) :
    Separated (act P h) (act Q h) := by
  intro A B
  let L := AddMonoidAlgebra.ofCoeff A * P + AddMonoidAlgebra.ofCoeff B * Q
  have he : act L h = conv A (act P h) + conv B (act Q h) := by
    unfold L
    rw [act_add,act_mul,act_mul]
    rfl
  by_cases hx : L = 0
  · left;rw [← he,hx,act_zero]
  obtain ⟨n,hL⟩ := least_preserved hx h h0 hn
  rw [he] at hL
  have ht := ((conv_decay A _ hf).add (conv_decay B _ hg)).abs
  exact Or.inr (hL.trans (le_ciSup ht.bddAbove_range_of_cofinite n))

/-- Algebraic conclusion of the multiplier argument, prior to the Fourier construction. -/
theorem apply_separation (P Q : Laurent Γ) (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : Γ → ℝ) (h0 : h 0 = 1) (hn : ∀ x < 0, h x = 0)
    (hf : Summable (fun i => act P h i ^ 2)) (hg : Summable (fun i => act Q h i ^ 2))
    {K : ℝ} (hk : 1 ≤ K) (he : (∑' i, act P h i ^ 2)+(∑' i, act Q h i ^ 2) ≤ K) :
    ∃ A B : Laurent Γ, A ≠ 0 ∧ B ≠ 0 ∧ P*B=Q*A ∧ length A.coeff + length B.coeff ≤ C₀ K := by
  obtain ⟨a,b,hab,hcost,hrel⟩ := discrete_separation _ _ hk hf hg he
    (product_separation P Q h h0 hn hf hg)
  let U : Laurent Γ := AddMonoidAlgebra.ofCoeff a
  let V : Laurent Γ := AddMonoidAlgebra.ofCoeff b
  have hL : U*P+V*Q=0 := by
    by_contra hne
    obtain ⟨n,hv⟩ := least_preserved hne h h0 hn
    rw [act_add,act_mul,act_mul,show act U (act P h)+act V (act Q h)=0 from hrel] at hv
    norm_num at hv
  have hu : U ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_add] at hL
    have hz' := (mul_eq_zero.mp hL).resolve_right hq
    rcases hab with ha|hb
    · exact ha (congrArg AddMonoidAlgebra.coeff hz)
    · exact hb (congrArg AddMonoidAlgebra.coeff hz')
  have hv : V ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hL
    exact (mul_ne_zero hu hp) hL
  refine ⟨-V,U,neg_ne_zero.mpr hv,hu,?_,?_⟩
  · rw [mul_neg,mul_comm P,mul_comm Q]
    exact eq_neg_of_add_eq_zero_left hL
  · rw [AddMonoidAlgebra.coeff_neg,add_comm]
    have hx : length (-b) = length b := by
      unfold length
      rw [Finsupp.sum_neg_index (by simp)]
      simp
    change length a + length (-b) ≤ _
    rwa [hx]

end Manuscript.D23
