module

public import Boyd.Entropy.LocalVariance

@[expose] public section

open Real Finset
open scoped Pointwise
noncomputable section
namespace Manuscript.D23
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

/-- The uniform choice of shifts precedes the choice of a finite set of
output coordinates. This permits applying the bound to their support union. -/
theorem comparison (a : Γ → ℝ) {K : ℝ} (hK : 1 ≤ K) (ha : Summable a)
    (hp : ∀ x, 0 ≤ a x) (ht : ∑' x, a x ≤ K)
    (M : ℕ) (he : M = alphabet K) :
    ∃ I : Finset Γ, I.Nonempty ∧ I.card ≤ U (idx K M (depth K M)) ∧
      ∀ (S : Finset Γ) (H : Γ → ℝ),
      (∀ z, H z ≤ log (20*(1+√(localV M I a z)))) →
      (∀ z, H z ≤ 10^5 * min (localV M I a z) ((localV M I a z)^2)) →
      ∑ z ∈ S, H z < 2*I.card*log (2*M+1:ℝ) := by
  have hm : 0 < M := by rw [he]; exact lt_of_lt_of_le (by norm_num) (alphabet_bound hK)
  have hk : 0 < K := by linarith
  obtain ⟨T,hT,hR⟩ := ranking ha
  obtain ⟨j,hj,hgap⟩ := light_layer hK hm ha hp ht hT
  let k := idx K M j
  let L := idx K M (j+1)
  have hkl : k < L := idx_strict hK hm (Nat.lt_succ_self j)
  obtain ⟨I,hI,hcard,hgrowth⟩ := shifts (T k) (hR k).1
  refine ⟨I,hI,hcard.trans (U_mono ((idx_strict hK hm).monotone hj.le)),?_⟩
  intro S H hbig hsmall
  let F := S ∩ (I+T k)
  let B := S \ F
  let x := part a (T L \ T k)
  let y := fun z => if z ∈ T L then 0 else a z
  have hx : ∀ z, 0 ≤ x z := by intro z; unfold x part;split;exact hp z;exact le_rfl
  have hy : ∀ z, 0 ≤ y z := by intro z; unfold y;split;exact le_rfl;exact hp z
  have hys : ∀ z, y z ≤ a z := by intro z; unfold y;split;exact hp z;exact le_rfl
  have hy' := Summable.of_nonneg_of_le hy hys ha
  have hxs : ∀ z ∉ T L \ T k, x z = 0 := fun z hz => by simp [x,part,hz]
  have hxt : ∑' z, x z ≤ gap M := by
    rw [tsum_eq_sum hxs]
    apply le_trans _ hgap
    exact sum_le_sum fun z hz => by simp [x,part,show z ∈ T L \ T k from hz]
  have hxn := local_total M I B (summable_of_ne_finset_zero hxs) hx hxt
  have hx1 : ∑ z ∈ B, localV M I x z ≤ I.card / (10^8:ℝ) := by
    apply hxn.trans
    unfold gap
    exact le_of_eq (by field_simp)
  have hy2 := local_total M I B hy' hy ((hy'.tsum_le_tsum hys ha).trans ht)
  have hy3 (z : Γ) (_ : z ∈ B) : localV M I y z ≤ 1/(10^9*((M:ℝ)^2*K)) := by
    apply le_trans _ (tiny hm hK hcard)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh : ∀ i ∈ I, y (z-i) ≤ K/L := by
      intro i _
      unfold y
      split_ifs with h
      · positivity
      exact ranked_tail ha hp ht (Nat.zero_le k |>.trans_lt hkl) (hR L) h
    have hb := sum_le_card_nsmul I _ _ hh
    rw [nsmul_eq_mul] at hb
    simpa only [L,idx,k] using hb
  have heq (z : Γ) (hz : z ∈ B) :
      localV M I a z = localV M I x z + localV M I y z :=
    local_split (T₀:=T k) (T:=T L) I M a (fun hn =>
      (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hn⟩))
  have hn : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hB := outside_sum B hn (by positivity : 0 < (M:ℝ)^2*K)
    (localV M I x) (localV M I y) H (local_nonneg M I hx) (local_nonneg M I hy)
    (fun z hz => by rw [← heq z hz]; exact hsmall z) hx1 hy2 hy3
  have hF : ∑ z ∈ F, H z ≤ 6/5*I.card*headCap M K := by
    have hh (z : Γ) (_ : z ∈ F) : H z ≤ headCap M K := by
      apply (hbig z).trans
      apply log_le_log (by positivity)
      have hsq := sqrt_le_sqrt (local_bound M I ha hp ht z)
      rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)] at hsq
      linarith
    have h' := sum_le_card_nsmul F H _ hh
    rw [nsmul_eq_mul] at h'
    have hcf := (Nat.mul_le_mul_left 5 (card_le_card
      (show F ⊆ I+T k from inter_subset_right))).trans hgrowth
    have hcl : 5*(F.card:ℝ) ≤ 6*I.card := by exact_mod_cast hcf
    exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (head_pos (by positivity)))
  have hs : ∑ z ∈ B, H z + ∑ z ∈ F, H z = ∑ z ∈ S, H z := sum_sdiff inter_subset_left
  linarith only [hs,hF,hB,mul_lt_mul_of_pos_left (strict_comparison hK he) hn]

end Manuscript.D23
