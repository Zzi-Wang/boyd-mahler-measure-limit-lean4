module

public import Boyd.Sparse.FejerMeans
public import Mathlib.Tactic.Order
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

def Herm (F : Trig s) := ∀ x, F (-x) = conj (F x)

theorem real_coeff {F : Trig s} (hf : Herm F) (m : Index s) :
    conj (cf F m) = cf F m := by
  let _ := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure (Torus s))
  rw [cf_def,← integral_conj,← integral_neg_eq_self (fun t => charF (-m) t * F t) volume]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul,hf t,char_inv,char_neg (-m)]

theorem real_function {F : Trig s} (hf : ∀ x, conj (F x) = F x) (m : Index s) :
    cf F (-m) = conj (cf F m) := by
  rw [cf_def,cf_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,hf x,char_neg (-m)]

def plus (B : Finset (Index s)) (F : Trig s) : Trig s :=
  ((B.card:ℂ)⁻¹) • ∑ i ∈ B, ∑ j ∈ B, if j < i then cf F (i-j) • charF (i-j) else 0

theorem split_mean {B : Finset (Index s)} (hb : B.Nonempty)
    {F : Trig s} (hr : ∀ x, conj (F x) = F x) (x : Torus s) :
    meanOp B F x = cf F 0 + (plus B F x + conj (plus B F x)) := by
  let z (i j : Index s) := cf F (i-j)*charF (i-j) x
  let p (i j : Index s) := if j < i then z i j else 0
  have h (i j : Index s) :
      z i j = (if i=j then cf F 0 else 0) + (p i j + conj (p j i)) := by
    rcases lt_trichotomy i j with h|h|h
    · have he : z j i = conj (z i j) := by
        unfold z
        rw [← neg_sub i j,real_function hr,char_neg,map_mul]
      unfold p
      split_ifs <;> first | order | simp [he]
    · subst j
      unfold p
      split_ifs <;> first | order | simp [z,char_zero]
    · unfold p
      split_ifs <;> first | order | simp
  have hdiag : ∑ i ∈ B, ∑ j ∈ B, (if i=j then cf F 0 else 0) = (B.card:ℂ)*cf F 0 := by
    rw [sum_congr rfl (g:=fun _ => cf F 0) (fun i hi => by rw [sum_ite_eq,ite_eq_left hi]),
      sum_const,nsmul_eq_mul]
  have hplus : plus B F x = ((B.card:ℂ)⁻¹)*(∑ i ∈ B, ∑ j ∈ B, p i j) := by
    simp only [plus,smul_apply,smul_eq_mul,_root_.sum_apply,p,z]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  have h0 : (B.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hb).ne'
  rw [hplus,map_mul,map_inv₀,map_natCast]
  simp only [meanOp,smul_apply,smul_eq_mul,_root_.sum_apply]
  change (B.card:ℂ)⁻¹ * (∑ i ∈ B, ∑ j ∈ B, z i j) = _
  simp_rw [h,sum_add_distrib]
  rw [hdiag, sum_comm (f:=fun i j => conj (p j i)),mul_add,inv_mul_cancel_left₀ h0]
  simp only [map_sum,mul_add]

theorem plus_herm {F : Trig s} (hf : Herm F) (B : Finset (Index s)) : Herm (plus B F) := by
  intro x
  simp only [plus,smul_apply,smul_eq_mul,_root_.sum_apply,map_mul,map_inv₀,map_natCast,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp [real_coeff hf,char_inv]
  exact Or.inl (by rw [← neg_sub i j,char_neg])

theorem plus_pos (B : Finset (Index s)) (F : Trig s) (G : Trig s)
    (hG : ∀ i < 0, cf G i = 0) (m : Index s) (hm : m ≤ 0) :
    cf (plus B F * G) m = 0 := by
  rw [plus,smul_mul_assoc,cf_smul,sum_mul,cf_sum]
  rw [sum_eq_zero,mul_zero]
  intro i _
  rw [sum_mul,cf_sum]
  apply sum_eq_zero
  intro j _
  split_ifs with h
  · rw [smul_mul_assoc,cf_smul,cf_mul_char,hG _ (by
      apply sub_neg.mpr; exact hm.trans_lt (sub_pos.mpr h)),mul_zero]
  · simp [cf_def]

end Manuscript.D23
