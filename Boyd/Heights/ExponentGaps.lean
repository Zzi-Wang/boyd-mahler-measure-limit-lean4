module

public import Boyd.Heights.Dobrowolski

@[expose] public section

open Finset Polynomial NumberField
open scoped Polynomial

noncomputable section
namespace Manuscript.D26

/-- The sum of the absolute values of the integer coefficients. -/
def coefficientLength (p : ℤ[X]) : ℝ :=
  ∑ i ∈ p.support, |(p.coeff i : ℝ)|

private theorem infinitePlace_aeval_le {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (p : ℤ[X]) {x : K} (hx : w x ≤ 1) :
    w (aeval x p) ≤ coefficientLength p := by
  have hcoeff (a : ℤ) : w (a : K) = |(a : ℝ)| := by
    rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
  have hsum (S : Finset ℕ) (f : ℕ → K) : w (∑ i ∈ S, f i) ≤ ∑ i ∈ S, w (f i) := by
    simp only [← InfinitePlace.norm_embedding_eq, map_sum]
    exact norm_sum_le _ _
  calc
    w (aeval x p) = w (∑ i ∈ p.support, (p.coeff i : K) * x ^ i) := by
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      simp only [map_sum, map_mul, aeval_C, aeval_X_pow]
      rfl
    _ ≤ ∑ i ∈ p.support, w ((p.coeff i : K) * x ^ i) := hsum _ _
    _ ≤ coefficientLength p := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, map_pow, hcoeff]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (apply_nonneg w x) hx)

private theorem finitePlace_aeval_le {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (p : ℤ[X]) {x : K} (hx : w x ≤ 1) :
    w (aeval x p) ≤ 1 := by
  classical
  have hsum (S : Finset ℕ) (f : ℕ → K) (hf : ∀ i ∈ S, w (f i) ≤ 1) : w (∑ i ∈ S, f i) ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (FinitePlace.add_le w _ _).trans (max_le (hf i (mem_insert_self _ _))
        (ih (fun j hj => hf j (mem_insert_of_mem hj))))
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, aeval_X_pow]
  apply hsum
  intro i _
  rw [map_mul, map_pow]
  exact mul_le_mul
    (finitePlace_le_one_of_isIntegral (isIntegral_intCast (p.coeff i)) w)
    (pow_le_one₀ (apply_nonneg w x) hx) (pow_nonneg (apply_nonneg w x) _) zero_le_one
    |>.trans_eq (one_mul _)

private theorem local_gap_bound {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    {ξ y t : K} (hξ : ξ ≠ 0) (d : ℕ) (hy : y = ξ ^ d * t) {C : ℝ}
    (hLow : w ξ⁻¹ ≤ 1 → w y ≤ C) (hHigh : w ξ ≤ 1 → w t ≤ C) :
    w y * (max 1 (w ξ⁻¹)) ^ d ≤ C := by
  by_cases h : 1 ≤ w ξ
  · have hinv : w ξ⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
    simpa only [max_eq_left hinv, one_pow, mul_one] using hLow hinv
  · have h' : w ξ ≤ 1 := (lt_of_not_ge h).le
    have hp : 0 < w ξ := w.pos hξ
    have hinv : 1 ≤ w ξ⁻¹ := by rw [map_inv₀]; exact (one_le_inv₀ hp).mpr h'
    rw [max_eq_right hinv, hy, map_mul, map_pow, map_inv₀, inv_pow, mul_comm (w ξ ^ d),
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
    exact hHigh h'

/-- Gap estimate from the product formula. At a nonzero root, a split into a
lower and an upper block separated by `d` forces `d * h(ξ)` to be bounded by
the logarithm of the coefficient length whenever the blocks do not vanish. -/
theorem weilHeight_mul_le_of_nonzero_gap {K : Type*} [Field K] [NumberField K]
    {ξ : K} (hξ : ξ ≠ 0) (d : ℕ) (low high : ℤ[X]) {C : ℝ} (hC : 0 < C)
    (hLow : coefficientLength low ≤ C) (hHigh : coefficientLength high ≤ C)
    (hn : aeval ξ⁻¹ low ≠ 0)
    (he : aeval ξ⁻¹ low = ξ ^ d * aeval ξ high) :
    (d : ℝ) * weilHeight ξ ≤ Real.log C := by
  let y : K := aeval ξ⁻¹ low
  let u : K := ξ⁻¹
  have hu : u ≠ 0 := inv_ne_zero hξ
  have hlog (w : AbsoluteValue K ℝ) {B : ℝ} (hB : 0 < B)
      (hb : w y * (max 1 (w u)) ^ d ≤ B) :
      Real.log (w y) + (d : ℝ) * Real.log (max 1 (w u)) ≤ Real.log B := by
    have hwy : 0 < w y := w.pos hn
    have hw : 0 < max 1 (w u) := zero_lt_one.trans_le (le_max_left _ _)
    have hh := Real.log_le_log (mul_pos hwy (pow_pos hw d)) hb
    rw [Real.log_mul hwy.ne' (pow_ne_zero _ hw.ne'), Real.log_pow] at hh
    exact hh
  have hinf (w : InfinitePlace K) : Real.log (w y) + (d : ℝ) * Real.log (max 1 (w u)) ≤
      Real.log C := hlog w.val hC (local_gap_bound w.val hξ d he
        (fun hw => (infinitePlace_aeval_le w low hw).trans hLow)
        (fun hw => (infinitePlace_aeval_le w high hw).trans hHigh))
  have hfin (w : FinitePlace K) : Real.log (w y) + (d : ℝ) * Real.log (max 1 (w u)) ≤ 0 := by
    rw [← Real.log_one]
    exact hlog w.val one_pos (local_gap_bound w.val hξ d he
      (finitePlace_aeval_le w low) (finitePlace_aeval_le w high))
  have hinf_sum :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      (d : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (w u))) ≤
        (Module.finrank ℚ K : ℝ) * Real.log C := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
      mul_le_mul_of_nonneg_left (hinf w) (Nat.cast_nonneg w.mult))
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (d : ℝ),
      ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h
    exact h
  have hux := hasFiniteSupport_log_max_finitePlace hu
  have hyx := hasFiniteSupport_log_finitePlace hn
  have hfin_sum :
      (∑ᶠ w : FinitePlace K, Real.log (w y)) +
      (d : ℝ) * (∑ᶠ w : FinitePlace K, Real.log (max 1 (w u))) ≤ 0 := by
    let S := (hyx.union hux).toFinset
    have hyS : (fun w : FinitePlace K => Real.log (w y)).support ⊆ (S : Set _) := by
      intro w hw
      exact (Set.Finite.mem_toFinset _).mpr (Or.inl hw)
    have huS : (fun w : FinitePlace K => Real.log (max 1 (w u))).support ⊆ (S : Set _) := by
      intro w hw
      exact (Set.Finite.mem_toFinset _).mpr (Or.inr hw)
    rw [finsum_eq_sum_of_support_subset _ hyS, finsum_eq_sum_of_support_subset _ huS,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos (fun w _ => hfin w)
  have hpf := sum_log_places_eq_zero hn
  have hb : (d : ℝ) * ((∑ w : InfinitePlace K, (w.mult : ℝ) *
      Real.log (max 1 (w u))) + ∑ᶠ w : FinitePlace K, Real.log (max 1 (w u))) ≤
        (Module.finrank ℚ K : ℝ) * Real.log C := by
    linarith only [hinf_sum, hfin_sum, hpf]
  rw [← weilHeight_inv ξ]
  change (d : ℝ) * weilHeight u ≤ _
  rw [weilHeight, ← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (finrank_rat_pos K)]
  simpa only [mul_comm (Real.log C)] using hb

private theorem coefficientLength_sum_monomial_le {I : Type*} (S : Finset I)
    (e : I → ℕ) (c : I → ℤ) (he : Set.InjOn e S) :
    coefficientLength (∑ i ∈ S, monomial (e i) (c i)) ≤ ∑ i ∈ S, |(c i : ℝ)| := by
  classical
  let p : ℤ[X] := ∑ i ∈ S, monomial (e i) (c i)
  have coeff (k : ℕ) : p.coeff k = ∑ i ∈ S, if e i = k then c i else 0 := by
    simp only [p, Polynomial.finsetSum_coeff, coeff_monomial, Finsupp.single_apply, eq_comm]
  have supp : p.support ⊆ S.image e := by
    intro k hk
    by_contra hn
    apply (Polynomial.mem_support_iff.mp hk)
    rw [coeff]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => hn (Finset.mem_image.mpr ⟨i, hi, h⟩))
  have coeff_at (i : I) (hi : i ∈ S) : p.coeff (e i) = c i := by
    rw [coeff, Finset.sum_eq_single_of_mem i hi (fun j hj hji => ?_), ite_eq_left rfl]
    exact ite_eq_right (fun h => hji (he hj hi h))
  calc
    coefficientLength p ≤ ∑ i ∈ S.image e, |(p.coeff i : ℝ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg supp (fun _ _ _ => abs_nonneg _)
    _ = ∑ i ∈ S, |(c i : ℝ)| := by
      rw [Finset.sum_image (fun i hi j hj h => he hi hj h)]
      exact Finset.sum_congr rfl (fun i hi => by rw [coeff_at i hi])

/-- The gap estimate for a vanishing sum of integer multiples of powers.
The two groups of exponents lie on opposite sides of the gap and the lower
partial sum is nonzero. -/
theorem weilHeight_mul_le_of_exponent_gap {K : Type*} [Field K] [NumberField K]
    {ξ : K} (hξ : ξ ≠ 0) (L U : Finset ℤ) (c : ℤ → ℤ) {r : ℤ} (d : ℕ)
    (hL : ∀ j ∈ L, j ≤ r) (hU : ∀ j ∈ U, r + (d : ℤ) ≤ j)
    (hzero : (∑ j ∈ L, (c j : K) * ξ ^ j) + ∑ j ∈ U, (c j : K) * ξ ^ j = 0)
    (hn : (∑ j ∈ L, (c j : K) * ξ ^ j) ≠ 0) {C : ℝ} (hC : 0 < C)
    (hCL : ∑ j ∈ L, |(c j : ℝ)| ≤ C) (hCU : ∑ j ∈ U, |(c j : ℝ)| ≤ C) :
    (d : ℝ) * weilHeight ξ ≤ Real.log C := by
  let low : ℤ[X] := ∑ j ∈ L, monomial (r - j).toNat (c j)
  let high : ℤ[X] := ∑ j ∈ U, monomial (j - (r + d)).toNat (-c j)
  have hl (i : ℤ) (hi : i ∈ L) : 0 ≤ r - i := sub_nonneg.mpr (hL i hi)
  have hu (i : ℤ) (hi : i ∈ U) : 0 ≤ i - (r + d) := sub_nonneg.mpr (hU i hi)
  have hIl : Set.InjOn (fun j : ℤ => (r - j).toNat) L := by
    intro i hi j hj h
    have he : ((r - i).toNat : ℤ) = ((r - j).toNat : ℤ) := congrArg Int.ofNat h
    rw [Int.toNat_of_nonneg (hl i hi), Int.toNat_of_nonneg (hl j hj)] at he
    omega
  have hIu : Set.InjOn (fun j : ℤ => (j - (r + d)).toNat) U := by
    intro i hi j hj h
    have he : ((i - (r + d)).toNat : ℤ) = ((j - (r + d)).toNat : ℤ) := congrArg Int.ofNat h
    rw [Int.toNat_of_nonneg (hu i hi), Int.toNat_of_nonneg (hu j hj)] at he
    omega
  have hLow : coefficientLength low ≤ C :=
    (coefficientLength_sum_monomial_le L _ c hIl).trans hCL
  have hHigh : coefficientLength high ≤ C := by
    refine (coefficientLength_sum_monomial_le U _ (fun j => -c j) hIu).trans ?_
    simpa only [Int.cast_neg, abs_neg] using hCU
  have heL : aeval ξ⁻¹ low = ξ ^ (-r) * ∑ j ∈ L, (c j : K) * ξ ^ j := by
    simp only [low, map_sum, aeval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← zpow_natCast, Int.toNat_of_nonneg (hl j hj), inv_zpow, ← zpow_neg,
      show -(r - j) = -r + j by ring, zpow_add₀ hξ]
    change (c j : K) * (ξ ^ (-r) * ξ ^ j) = ξ ^ (-r) * ((c j : K) * ξ ^ j)
    ring
  have heU : ξ ^ d * aeval ξ high = -(ξ ^ (-r) * ∑ j ∈ U, (c j : K) * ξ ^ j) := by
    simp only [high, map_sum, aeval_monomial, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← zpow_natCast ξ d, ← zpow_natCast ξ (j - (r + ↑d)).toNat,
      Int.toNat_of_nonneg (hu j hj), mul_left_comm, ← zpow_add₀ hξ,
      show (d : ℤ) + (j - (r + d)) = -r + j by ring, zpow_add₀ hξ, map_neg]
    change (-((c j : ℤ) : K)) * (ξ ^ (-r) * ξ ^ j) = -(ξ ^ (-r) * ((c j : K) * ξ ^ j))
    ring
  apply weilHeight_mul_le_of_nonzero_gap hξ d low high hC hLow hHigh
  · rw [heL]
    exact mul_ne_zero (zpow_ne_zero _ hξ) hn
  · rw [heL, heU, eq_neg_of_add_eq_zero_left hzero, mul_neg]

/-- In a vanishing sum with no nonempty proper vanishing subsum, the width
times the height is bounded by the sum of the bounds on the consecutive gaps.
This also bounds the difference of any two exponents in the sum. -/
theorem exponent_difference_mul_height_le {K : Type*} [Field K] [NumberField K]
    {ξ : K} (hξ : ξ ≠ 0) (S : Finset ℤ) (c : ℤ → ℤ) {C : ℝ} (hC : 1 ≤ C)
    (hlen : ∑ j ∈ S, |(c j : ℝ)| ≤ C)
    (hzero : ∑ j ∈ S, (c j : K) * ξ ^ j = 0)
    (hn : ∀ T : Finset ℤ, T ⊂ S → T.Nonempty → ∑ j ∈ T, (c j : K) * ξ ^ j ≠ 0)
    {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    |((x - y : ℤ) : ℝ)| * weilHeight ξ ≤ (S.card - 1 : ℕ) * Real.log C := by
  classical
  let e := S.orderIsoOfFin rfl
  let u (i : Fin S.card) : ℤ := (e i).val
  have hu : StrictMono u := fun _ _ h => e.strictMono h
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  let first : Fin S.card := ⟨0, hpos⟩
  let last : Fin S.card := ⟨S.card - 1, by omega⟩
  have hstep (i : ℕ) (hi : i + 1 < S.card) :
      ((u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ : ℤ) : ℝ) * weilHeight ξ ≤ Real.log C := by
    let a : Fin S.card := ⟨i, by omega⟩
    let b : Fin S.card := ⟨i + 1, hi⟩
    let r := u a
    let s := u b
    have hab : a < b := Nat.lt_succ_self _
    have hrs : r < s := hu hab
    let L := S.filter (fun j => j ≤ r)
    let U := S.filter (fun j => ¬j ≤ r)
    have hL : ∀ j ∈ L, j ≤ r := fun j hj => (Finset.mem_filter.mp hj).2
    have hU : ∀ j ∈ U, s ≤ j := by
      intro j hj
      obtain ⟨hjs, hrj⟩ := Finset.mem_filter.mp hj
      let k := e.symm ⟨j, hjs⟩
      have hk : u k = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjs⟩)
      have hak : a < k := hu.lt_iff_lt.mp (by rw [hk]; exact lt_of_not_ge hrj)
      have hbk : b ≤ k := Nat.succ_le_of_lt hak
      exact (hu.monotone hbk).trans_eq hk
    have hLsub : L ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h =>
      (not_le.mpr hrs) (hL s (h.symm ▸ (e b).property))⟩
    have hLne : L.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨(e a).property, le_rfl⟩⟩
    have hlz := hn L hLsub hLne
    have hsum : (∑ j ∈ L, (c j : K) * ξ ^ j) + (∑ j ∈ U, (c j : K) * ξ ^ j) = 0 := by
      rw [show (∑ j ∈ L, (c j : K) * ξ ^ j) + ∑ j ∈ U, (c j : K) * ξ ^ j =
        ∑ j ∈ S, (c j : K) * ξ ^ j from Finset.sum_filter_add_sum_filter_not _ _ _]
      exact hzero
    let d := (s - r).toNat
    have hd : (d : ℤ) = s - r := Int.toNat_of_nonneg (sub_nonneg.mpr hrs.le)
    have hb := weilHeight_mul_le_of_exponent_gap hξ L U c (r := r) d hL
      (by rw [hd, add_sub_cancel]; exact hU) hsum hlz (zero_lt_one.trans_le hC)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
        abs_nonneg _)).trans hlen)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
        abs_nonneg _)).trans hlen)
    have hcast : (d : ℝ) = ((s - r : ℤ) : ℝ) := by exact_mod_cast hd
    rwa [hcast] at hb
  have hfrom (i : ℕ) (hi : i < S.card) :
      ((u ⟨i, hi⟩ - u first : ℤ) : ℝ) * weilHeight ξ ≤ (i : ℝ) * Real.log C := by
    induction i with
    | zero => simp [first]
    | succ i ih =>
      have hi' : i < S.card := by omega
      have h₁ := ih hi'
      have h₂ := hstep i hi
      push_cast at h₁ h₂ ⊢
      linarith only [h₁, h₂]
  have inRange (z : ℤ) (hz : z ∈ S) : u first ≤ z ∧ z ≤ u last := by
    let i := e.symm ⟨z, hz⟩
    have hi : u i = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    have h₁ : first ≤ i := Nat.zero_le _
    have h₂ : i ≤ last := by
      change (i : ℕ) ≤ S.card - 1
      have := i.isLt
      omega
    rw [← hi]
    exact ⟨hu.monotone h₁, hu.monotone h₂⟩
  have hwidth : |x - y| ≤ u last - u first := by
    obtain ⟨hx₁, hx₂⟩ := inRange x hx
    obtain ⟨hy₁, hy₂⟩ := inRange y hy
    rw [abs_le]
    omega
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hwidth) (weilHeight_nonneg _)).trans
    (hfrom last.val last.isLt)

end Manuscript.D26
