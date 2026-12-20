module

public import Boyd.Sparse.FejerKernel

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

def cube (s n : ℕ) : Finset (Index s) :=
  (Fintype.piFinset (fun _ : Fin s => Icc (-(n:ℤ)) (n:ℤ))).map toLex.toEmbedding

theorem mem_cube {n : ℕ} {x : Index s} :
    x ∈ cube s n ↔ ∀ i, -(n:ℤ) ≤ ofLex x i ∧ ofLex x i ≤ n := by
  rw [cube,Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    exact mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  · intro h
    exact ⟨ofLex x,Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (h i)),rfl⟩

theorem cube_card (s n : ℕ) : (cube s n).card = (2*n+1)^s := by
  rw [cube,card_map,Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem cube_pos (s n : ℕ) : (cube s n).Nonempty := by
  rw [← card_pos,cube_card]; positivity

theorem cube_contains (m : Index s) :
    ∃ k : ℕ, ∀ n, cube s n ⊆ (cube s (n+k)).filter (fun i => i-m ∈ cube s (n+k)) := by
  let k := univ.sup (fun i => (ofLex m i).natAbs)
  refine ⟨k,fun n x hx => ?_⟩
  have h (i : Fin s) : (ofLex m i).natAbs ≤ k :=
    le_sup (f:=fun i => (ofLex m i).natAbs) (mem_univ i)
  rw [mem_filter,mem_cube,mem_cube]
  constructor
  · intro i
    have := mem_cube.mp hx i
    omega
  · intro i
    rw [ofLex_sub,Pi.sub_apply]
    have := mem_cube.mp hx i
    have := h i
    omega

theorem cube_ratio (s k : ℕ) :
    Tendsto (fun n => ((cube s n).card:ℝ) / (cube s (n+k)).card) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => 2*((n:ℝ)+k)+1) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=2*(k:ℝ))).div_atTop hd)).pow s
  rw [sub_zero,one_pow] at h
  apply h.congr'
  filter_upwards with n
  rw [cube_card,cube_card]
  push_cast
  rw [← div_pow]
  congr 1
  field_simp
  ring

theorem cube_char (m : Index s) :
    Tendsto (fun n => meanOp (cube s n) (charF m)) atTop (𝓝 (charF m)) := by
  let C (n : ℕ) := (cube s n).filter (fun i => i-m ∈ cube s n)
  obtain ⟨k,hk⟩ := cube_contains m
  have ht : Tendsto (fun n => ((C n).card:ℝ) / (cube s n).card) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (cube_ratio s k) tendsto_const_nhds ?_ ?_
    · intro n
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (hk n)) (by positivity)
    · intro n
      have hp : 0 < ((cube s (n+k)).card:ℝ) := by exact_mod_cast card_pos.mpr (cube_pos s (n+k))
      exact (div_le_one hp).mpr (by exact_mod_cast card_filter_le _ _)
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).smul
    (tendsto_const_nhds (x:=charF m))
  rw [Complex.ofReal_one,one_smul] at hh
  apply hh.congr'
  filter_upwards with n
  rw [mean_char,Function.comp_apply,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,div_eq_inv_mul]

end Manuscript.D23
