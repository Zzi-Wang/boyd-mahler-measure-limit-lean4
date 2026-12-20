module

public import Boyd.Entropy.PointwiseBounds
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open ProbabilityTheory MeasureTheory Real Finset Filter
open scoped NNReal
noncomputable section
namespace Manuscript.D23

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def atom (μ : Measure Ω) (Y : Ω → ℤ) (i : ℤ) := μ.real {ω | Y ω = i}
def ent (μ : Measure Ω) (Y : Ω → ℤ) := ∑' i, negMulLog (atom μ Y i)

theorem ntail_entropy {v : ℝ≥0} {Z : Ω → ℝ} (hs : HasSubgaussianMGF Z v μ)
    (i : ℤ) (k : ℕ) (hk : 1 ≤ k) (hi : |(i:ℝ)| = k) :
    negMulLog (atom μ (digit ∘ Z) i) ≤ 2 * bump v k := by
  have h := digit_tail hs (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
  have hx : {ω | (digit ∘ Z) ω = i} ⊆ {ω | (k:ℝ) ≤ |(digit (Z ω):ℝ)|} := by
    intro ω hw
    change digit (Z ω) = i at hw
    simp [hw,hi]
  have ha : atom μ (digit ∘ Z) i ≤ 2 * exp (-((k:ℝ)^2)/(32*v)) :=
    (measureReal_mono hx).trans h
  apply (negLog_le_sqrt (show 0 ≤ atom μ (digit ∘ Z) i from measureReal_nonneg)).trans
  unfold bump
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,ha.trans ?_⟩
  rw [mul_pow,sq (exp _), ← exp_add,
    show -((k:ℝ)^2)/(64*v) + -((k:ℝ)^2)/(64*v) = -((k:ℝ)^2)/(32*v) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le

theorem zero_entropy {v : ℝ≥0} {Z : Ω → ℝ} (hm : Measurable Z)
    (hs : HasSubgaussianMGF Z v μ) :
    negMulLog (atom μ (digit ∘ Z) 0) ≤ 2 * bump v 1 := by
  have he : Measurable (digit ∘ Z) := Int.measurable_floor.comp (show Measurable (fun ω => 2*Z ω+1/2) by fun_prop)
  have ht : {ω | (digit ∘ Z) ω = 0}ᶜ ⊆ {ω | 1 ≤ |(digit (Z ω):ℝ)|} := by
    intro ω hω
    exact_mod_cast (Int.one_le_abs (show digit (Z ω) ≠ 0 from hω))
  have hd := (measureReal_mono ht).trans (digit_tail hs (le_refl 1))
  rw [measureReal_compl (show MeasurableSet {ω | (digit ∘ Z) ω = 0} from (measurableSet_singleton 0).preimage he),probReal_univ] at hd
  have hprob : 0 ≤ atom μ (digit ∘ Z) 0 := measureReal_nonneg
  have h0 : negMulLog (atom μ (digit ∘ Z) 0) ≤ 1 - atom μ (digit ∘ Z) 0 := by
    simp only [negMulLog_eq_neg]
    linarith [self_sub_one_le_mul_log hprob]
  apply (h0.trans hd).trans
  unfold bump
  rw [Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hle : 0 ≤ (v:ℝ) := by positivity
  rcases hle.eq_or_lt with h|h
  · simp [← h]
  field_simp
  norm_num

theorem box_entropy {v : ℝ≥0} {Z : Ω → ℝ} (hm : Measurable Z)
    (hs : HasSubgaussianMGF Z v μ) (n : ℕ) :
    (∑ i ∈ Icc (-(n:ℤ)) (n:ℤ), negMulLog (atom μ (digit ∘ Z) i)) ≤
      2 * bump v 1 + 4 * ∑ j ∈ range n, bump v (j+1) := by
  induction n with
  | zero => simpa using zero_entropy hm hs
  | succ n ih =>
    have he : Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
        insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext i; simp only [mem_Icc,mem_insert];omega
    rw [he,sum_insert (by simp only [mem_Icc,mem_insert];omega),
      sum_insert (by simp only [mem_Icc];omega),sum_range_succ]
    have hl := ntail_entropy hs (-((n+1:ℕ):ℤ)) (n+1) (by omega) (by simp only [Int.cast_neg,Int.cast_natCast,abs_neg, Nat.abs_cast])
    have hr := ntail_entropy hs ((n+1:ℕ):ℤ) (n+1) (by omega) (by simp only [Int.cast_natCast,Nat.abs_cast])
    linarith

theorem small_entropy {v : ℝ≥0} {Z : Ω → ℝ} (hm : Measurable Z)
    (hs : HasSubgaussianMGF Z v μ) :
    ent μ (digit ∘ Z) ≤ 10^5 * min (v:ℝ) ((v:ℝ)^2) := by
  have hn : ∀ i, 0 ≤ negMulLog (atom μ (digit ∘ Z) i) :=
    fun _ => negMulLog_nonneg measureReal_nonneg measureReal_le_one
  by_cases h : v = 0
  · subst v
    have hz : (digit ∘ Z) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hs.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω,digit];norm_num
    have he (i : ℤ) : negMulLog (atom μ (digit ∘ Z) i) = 0 := by
      have hi : {ω | (digit ∘ Z) ω = i} =ᵐ[μ] {ω : Ω | (0:ℤ) = i} := by
        filter_upwards [hz] with ω he
        simp only [he]
      unfold atom
      rw [measureReal_congr hi]
      by_cases h0 : i = 0
      · simp [h0]
      simp [Ne.symm h0]
    simp [ent,he]
  have hv : 0 < (v:ℝ) := by exact_mod_cast (pos_of_ne_zero h)
  have hb (S : Finset ℤ) :
      ∑ i ∈ S, negMulLog (atom μ (digit ∘ Z) i) ≤ 10^5 * min (v:ℝ) ((v:ℝ)^2) := by
    let n := S.sup Int.natAbs + 1
    have hsub : S ⊆ Icc (-(n:ℤ)) (n:ℤ) := by
      intro i hi
      have hle := le_sup (f:=Int.natAbs) hi
      rw [mem_Icc]
      unfold n
      omega
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hn i)).trans
    apply (box_entropy hm hs n).trans
    apply le_trans _ (bump_sum hv n)
    have hh : bump v 1 ≤ ∑ j ∈ range n, bump v (j+1) :=
      single_le_sum (f:=fun j => bump v (j+1)) (fun j _ => (exp_pos _).le)
        (show 0 ∈ range n by simp [n])
    linarith
  exact tsum_le_of_sum_le' (by positivity) hb

end Manuscript.D23
