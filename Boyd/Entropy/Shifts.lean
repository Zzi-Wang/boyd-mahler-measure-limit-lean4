module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Real
open scoped Pointwise
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex 78–87. Same exponent and same cutoff as the text. -/
def U (k : ℕ) := (101*(k+1)^2)^k

theorem power_aux (k : ℕ) (r : ℝ) (hr : 101 < r) :
    (U k:ℝ) < r^((k+1)^2) := by
  have hg (j : ℕ) : 101*((j:ℝ)+1)^2 < r^(j+1) := by
    induction j with
    | zero => simpa using hr
    | succ j ih =>
      rw [pow_succ r (j+1),Nat.cast_succ]
      have hp : 0 < r := by linarith
      apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ih hp)
      nlinarith [mul_nonneg (sq_nonneg ((j:ℝ)+1)) (show 0 ≤ r-101 by linarith),
        Nat.cast_nonneg (α:=ℝ) j]
  have h1 : 1 < r^(k+1) := one_lt_pow₀ (by linarith) (by omega)
  unfold U
  push_cast
  calc
    _ ≤ (r^(k+1))^k := pow_le_pow_left₀ (by positivity) (hg k).le _
    _ < (r^(k+1))^(k+1) := pow_lt_pow_right₀ h1 (by omega)
    _ = _ := by rw [← pow_mul, sq]

set_option maxRecDepth 4096 in
theorem cutoff_strict (k : ℕ) :
    (U k:ℝ) < (6/5:ℝ)^(100*(k+1)^2) := by
  rw [pow_mul]
  exact power_aux k _ (by norm_num)

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

/-- The sums of at most b elements of S, including the empty sum. -/
def Ib (S : Finset Γ) (b : ℕ) : Finset Γ :=
  (univ.filter (fun m : S → Fin (b+1) => (∑ i, (m i).val) ≤ b)).image
    (fun m => ∑ i : S, (m i).val • i.val)

theorem Ib_zero (S : Finset Γ) (b : ℕ) : 0 ∈ Ib S b :=
  mem_image.mpr ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,by simp⟩,by simp⟩

theorem Ib_card (S : Finset Γ) (b : ℕ) : (Ib S b).card ≤ (b+1)^S.card := by
  unfold Ib
  exact card_image_le.trans ((card_filter_le _ _).trans (by simp))

theorem Ib_step (S : Finset Γ) (b : ℕ) : Ib S b + S ⊆ Ib S (b+1) := by
  intro z hz
  obtain ⟨x,hx,t,ht,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  let j : S := ⟨t,ht⟩
  let p (i : S) : Fin (b+2) := ⟨(m i).val + if i=j then 1 else 0,by split <;> omega⟩
  refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simp only [p,sum_add_distrib]
    simpa using (mem_filter.mp hm).2
  · simp only [p,add_smul,sum_add_distrib]
    congr 1
    rw [sum_eq_single j]
    · simp [j]
    · intro i _ h; simp [h]
    simp

set_option maxRecDepth 4096 in
theorem shifts (S : Finset Γ) {k : ℕ} (hk : S.card ≤ k) :
    ∃ I : Finset Γ, I.Nonempty ∧ I.card ≤ U k ∧ 5*(I+S).card ≤ 6*I.card := by
  let B := 100*(k+1)^2
  have hu (b : ℕ) (h : b ≤ B) : (Ib S b).card ≤ U k := by
    have hb : b+1 ≤ 101*(k+1)^2 := by unfold B at h; nlinarith
    exact (Ib_card S b).trans ((Nat.pow_le_pow_left hb _).trans
      (Nat.pow_le_pow_right (by positivity) hk))
  by_contra! h
  have grow : ∀ b ≤ B, (6/5:ℝ)^b ≤ (Ib S b).card := by
    intro b
    induction b with
    | zero =>
      intro _
      rw [pow_zero]
      exact_mod_cast (card_pos.mpr ⟨0,Ib_zero S 0⟩)
    | succ b ih =>
      intro hb
      have he := h (Ib S b) ⟨0,Ib_zero S b⟩ (hu b (by omega))
      have hh := he.trans_le (Nat.mul_le_mul_left 5 (card_le_card (Ib_step S b)))
      have hi : 6*((Ib S b).card:ℝ) < 5*((Ib S (b+1)).card:ℝ) := by exact_mod_cast hh
      rw [pow_succ]
      linarith only [hi,ih (by omega)]
  exact (not_le.mpr (cutoff_strict k)) ((grow B le_rfl).trans (by exact_mod_cast hu B le_rfl))

end Manuscript.D23
