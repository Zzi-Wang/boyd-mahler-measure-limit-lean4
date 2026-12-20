module

public import Boyd.Sparse.DiscreteSeparation
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open PowerSeries Finset Filter Real
open scoped Polynomial PowerSeries
noncomputable section
namespace Manuscript.D23

/- Draft 23, Theorem th:cantor, lines 118–120.
The coefficient model of H² uses square-summable Taylor coefficients. -/
def coeffSeq (f : ℂ⟦X⟧) (i : ℤ) :=
  if 0 ≤ i then (coeff i.toNat f).re else 0

def H2 (f : ℂ⟦X⟧) := Summable (fun i => ‖coeff i f‖^2)
def H2sq (f : ℂ⟦X⟧) := ∑' i, ‖coeff i f‖^2

theorem real_seq {f : ℂ⟦X⟧} (h : H2 f) :
    Summable (fun i => coeffSeq f i ^ 2) ∧
    (∑' i, coeffSeq f i ^ 2) ≤ H2sq f := by
  have hle (n : ℕ) : coeffSeq f n ^ 2 ≤ ‖coeff n f‖^2 := by
    simp only [coeffSeq,Int.natCast_nonneg,ite_true,Int.toNat_natCast]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hp := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hle h
  have hn : Summable (fun n : ℕ => coeffSeq f (-↑n)^2) := by
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    have ht : ¬ 0 ≤ -(n:ℤ) := by simp at hn;omega
    rw [coeffSeq,ite_eq_right ht]; norm_num
  refine ⟨summable_int_iff_summable_nat_and_neg.mpr ⟨hp,hn⟩,?_⟩
  have he (n : ℕ) : coeffSeq f (-(↑n + 1))^2 = 0 := by
    rw [coeffSeq,ite_eq_right (by omega)]
    norm_num
  have he' : Summable (fun n : ℕ => coeffSeq f (-(↑n + 1))^2) := by simp_rw [he]; exact summable_zero
  rw [tsum_of_nat_of_neg_add_one (f:=fun i => coeffSeq f i ^ 2) hp he']
  simp_rw [he,tsum_zero,add_zero]
  exact hp.tsum_le_tsum hle h

def shiftPoly (A : ℤ →₀ ℤ) (d : ℤ) : ℤ[X] :=
  ∑ i ∈ A.support, Polynomial.C (A i)*Polynomial.X ^ (i+d).toNat

def shiftOK (A : ℤ →₀ ℤ) (d : ℤ) := ∀ i ∈ A.support, 0 ≤ i+d

def polyLen (A : ℤ[X]) := ∑ i ∈ A.support, |(A.coeff i:ℝ)|

theorem shift_coeff {A : ℤ →₀ ℤ} {d : ℤ} (h : shiftOK A d)
    {i : ℤ} (hi : i ∈ A.support) : (shiftPoly A d).coeff (i+d).toNat = A i := by
  rw [shiftPoly, Polynomial.finsetSum_coeff, sum_eq_single_of_mem i hi,
    Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j hj hn
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right]
  have := h i hi
  have := h j hj
  omega

theorem shift_len {A : ℤ →₀ ℤ} {d : ℤ} (h : shiftOK A d) :
    polyLen (shiftPoly A d) = length A := by
  have he : (shiftPoly A d).support = A.support.image (fun i => (i+d).toNat) := by
    ext n
    rw [Polynomial.mem_support_iff,mem_image]
    constructor
    · contrapose!
      intro hn
      rw [shiftPoly,Polynomial.finsetSum_coeff]
      exact sum_eq_zero (fun i hi => by
        rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right];exact (hn i hi).symm)
    · rintro ⟨i,hi,rfl⟩
      rw [shift_coeff h hi]
      exact Finsupp.mem_support_iff.mp hi
  have hinj : Set.InjOn (fun i : ℤ => (i+d).toNat) A.support := by
    intro i hi j hj hij
    have := h i hi
    have := h j hj
    dsimp at hij
    omega
  rw [polyLen,he,sum_image hinj]
  exact sum_congr rfl (fun i hi => by rw [shift_coeff h hi])

theorem shift_nonzero {A : ℤ →₀ ℤ} {d : ℤ} (h : shiftOK A d) (ha : A ≠ 0) :
    shiftPoly A d ≠ 0 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ha
  have he := shift_coeff h hi
  intro hz
  rw [hz,Polynomial.coeff_zero] at he
  exact Finsupp.mem_support_iff.mp hi he.symm

theorem clear_pair (A B : ℤ →₀ ℤ) : ∃ d : ℤ, shiftOK A d ∧ shiftOK B d := by
  let T := insert (0:ℤ) (A.support ∪ B.support)
  have hh : T.Nonempty := ⟨0,mem_insert_self _ _⟩
  refine ⟨-T.min' hh,fun i hi => ?_,fun i hi => ?_⟩
  · have h := min'_le T i (by simp [T,hi])
    omega
  · have h := min'_le T i (by simp [T,hi])
    omega

abbrev castZ := PowerSeries.map (Int.castRingHom ℂ)

theorem cast_shift {A : ℤ →₀ ℤ} {d : ℤ} (h : shiftOK A d) (f : ℂ⟦X⟧) (n : ℕ) :
    (coeff n (castZ (shiftPoly A d) * f)).re = conv A (coeffSeq f) ((n:ℤ)-d) := by
  have hc : (shiftPoly A d : ℤ⟦X⟧) =
      ∑ i ∈ A.support, C (A i)*X ^ (i+d).toNat := by
    unfold shiftPoly
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change ((Polynomial.C (A i)*Polynomial.X ^ (i+d).toNat : ℤ[X]) : ℤ⟦X⟧) = _
    rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_C,Polynomial.coe_X]
  rw [hc,map_sum,sum_mul,map_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  have := h i hi
  rw [map_mul castZ,map_pow castZ,castZ,map_C,map_X,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  change (((A i:ℂ)*_):ℂ).re = (A i:ℝ)*coeffSeq f (n-d-i)
  rw [← Complex.ofReal_intCast,Complex.re_ofReal_mul,coeffSeq]
  split_ifs <;> try omega
  · rw [show n - (i+d).toNat = (n-d-i:ℤ).toNat by omega]
  · simp

end Manuscript.D23
