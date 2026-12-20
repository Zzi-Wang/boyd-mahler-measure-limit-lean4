module

public import Boyd.Entropy.TailComparison

@[expose] public section

open Real Finset
open scoped Pointwise
noncomputable section
namespace Manuscript.D23

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

def localV (M : ℕ) (I : Finset Γ) (a : Γ → ℝ) (x : Γ) :=
  (M:ℝ)^2 * ∑ i ∈ I, a (x-i)

omit [DecidableEq Γ] in
theorem local_nonneg (M : ℕ) (I : Finset Γ) {a : Γ → ℝ} (hp : ∀ x, 0 ≤ a x)
    (x : Γ) : 0 ≤ localV M I a x :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => hp _)

theorem local_bound (M : ℕ) (I : Finset Γ) {a : Γ → ℝ} (ha : Summable a)
    (hp : ∀ x, 0 ≤ a x) {K : ℝ} (hK : ∑' x, a x ≤ K) (x : Γ) : localV M I a x ≤ (M:ℝ)^2*K := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sum_image (s:=I) (g:=fun i => x-i) (f:=a)
    (show Function.Injective (fun i => x-i) from fun _ _ h => sub_right_inj.mp h).injOn]
  exact (ha.sum_le_tsum _ (fun i _ => hp i)).trans hK

theorem local_total (M : ℕ) (I S : Finset Γ) {a : Γ → ℝ} (ha : Summable a)
    (hp : ∀ x, 0 ≤ a x) {K : ℝ} (hK : ∑' x, a x ≤ K) :
    ∑ x ∈ S, localV M I a x ≤ (I.card:ℝ)*((M:ℝ)^2*K) := by
  unfold localV
  rw [← mul_sum, sum_comm]
  have h (i : Γ) (_ : i ∈ I) : ∑ x ∈ S, a (x-i) ≤ K := by
    rw [← sum_image (s:=S) (g:=fun x => x-i) (f:=a)
      (show Function.Injective (fun x => x-i) from fun _ _ h => sub_left_inj.mp h).injOn]
    exact (ha.sum_le_tsum _ (fun x _ => hp x)).trans hK
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (M:ℝ))).trans_eq (by ring)

theorem tiny {M n k : ℕ} {K : ℝ} (hm : 0 < M) (hk : 1 ≤ K) (hn : n ≤ U k) :
    (M:ℝ)^2*((n:ℝ)*(K/step K M k)) ≤ 1/(10^9*((M:ℝ)^2*K)) := by
  have hu : 0 < (U k:ℝ) := by exact_mod_cast (show 0 < U k from Nat.zero_le k |>.trans_lt (U_lower k))
  have hK : 0 < K := by linarith
  have ht : 10^9*(M:ℝ)^4*K^2*(U k:ℝ) ≤ step K M k := Nat.le_ceil _
  have hstep : 0 < (step K M k:ℝ) := lt_of_lt_of_le (by positivity) ht
  have hh : (n:ℝ) ≤ U k := by exact_mod_cast hn
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 10^9*(M:ℝ)^4*K^2)]

def part (a : Γ → ℝ) (S : Finset Γ) (x : Γ) := if x ∈ S then a x else 0

theorem local_split {T₀ T : Finset Γ} (I : Finset Γ) (M : ℕ) (a : Γ → ℝ)
    {x : Γ} (hx : x ∉ I+T₀) :
    localV M I a x = localV M I (part a (T \ T₀)) x +
      localV M I (fun y => if y ∈ T then 0 else a y) x := by
  unfold localV
  rw [← mul_add,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hout : x-i ∉ T₀ := fun h => hx (Finset.mem_add.mpr ⟨i,hi,x-i,h,by simp⟩)
  by_cases h : x-i ∈ T <;> simp [part,h,hout]

end Manuscript.D23
