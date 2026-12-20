module

public import Boyd.Entropy.Ranking
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset Real
open scoped Pointwise
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex 78–87. All indices are natural numbers. -/
def alphabet (K : ℝ) := ⌈10^6*K^2⌉₊
def depth (K : ℝ) (M : ℕ) := ⌈10^8*(M:ℝ)^2*K⌉₊ + 1
def step (K : ℝ) (M k : ℕ) := ⌈10^9*(M:ℝ)^4*K^2*(U k:ℝ)⌉₊
def idx (K : ℝ) (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => step K M (idx K M j)
def gap (M : ℕ) : ℝ := 1 / (10^8 * (M:ℝ)^2)

theorem alphabet_bound {K : ℝ} (hK : 1 ≤ K) :
    10^6 ≤ alphabet K := by
  have h := Nat.le_ceil (10^6*K^2)
  have hh : (10:ℝ)^6 ≤ (alphabet K:ℝ) := by unfold alphabet; nlinarith
  exact_mod_cast hh

theorem U_lower (k : ℕ) : k < U k := by
  unfold U
  by_cases h : k = 0
  · simp [h]
  have ht := Nat.pow_le_pow_right (by positivity : 0 < 101*(k+1)^2) (by omega : 1 ≤ k)
  rw [pow_one] at ht
  nlinarith

theorem U_mono : Monotone U := by
  intro a b h
  unfold U
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 101
    (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)) _).trans
    (Nat.pow_le_pow_right (by positivity) h)

theorem idx_strict {K : ℝ} (hK : 1 ≤ K) {M : ℕ} (hm : 1 ≤ M) :
    StrictMono (idx K M) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [idx]
  apply (U_lower _).trans_le
  generalize idx K M j = k
  unfold step
  have h : 1 ≤ (10:ℝ)^9 * (M:ℝ)^4 * K^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by exact_mod_cast hm))) (one_le_pow₀ hK)
  have hh := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (U k)) h).trans (Nat.le_ceil _)
  exact_mod_cast hh

theorem depth_gap {K : ℝ} {M : ℕ} (hm : 0 < M) : K < (depth K M:ℝ)*gap M := by
  unfold gap depth
  rw [← mul_div_assoc, mul_one,lt_div_iff₀ (by positivity)]
  push_cast
  linarith [Nat.le_ceil (10^8*(M:ℝ)^2*K)]

variable {Γ : Type*} [DecidableEq Γ]

theorem light_layer {a : Γ → ℝ} {K : ℝ} (hK : 1 ≤ K) {M : ℕ} (hm : 0 < M)
    (ha : Summable a) (hp : ∀ x, 0 ≤ a x) (ht : ∑' x, a x ≤ K)
    {T : ℕ → Finset Γ} (hT : Monotone T) :
    ∃ j < depth K M, ∑ i ∈ T (idx K M (j+1)) \ T (idx K M j), a i ≤ gap M := by
  have hi := (idx_strict hK hm).monotone
  let W := fun j => ∑ i ∈ T (idx K M j), a i
  by_contra! h
  have lower (n : ℕ) (hn : n ≤ depth K M) : (n:ℝ)*gap M ≤ W n := by
    induction n with
    | zero => simpa [W] using (sum_nonneg (s:=T (idx K M 0)) fun i _ => hp i)
    | succ n ih =>
      have he := sum_sdiff (f:=a) (hT (hi (Nat.le_succ n)))
      have hh := h n hn
      have hj := ih (by omega)
      unfold W at hj ⊢
      rw [Nat.cast_succ]
      linarith
  exact (not_le.mpr (depth_gap (K:=K) hm))
    ((lower _ le_rfl).trans ((ha.sum_le_tsum _ fun i _ => hp i).trans ht))

end Manuscript.D23
