module

public import Boyd.Curves.PlaneEvaluation

@[expose] public section

/-!
# Logarithmic slopes and translated subtori
-/

open Finset
noncomputable section
namespace Manuscript.D26
open Manuscript.D23

variable {L : Type} [Field L] [CharZero L] {q : ℕ}

/-- The logarithmic derivative of a monomial is linear in its exponents. -/
theorem log_weight (D : Derivation ℚ L L) {x y c : L}
    (hx : x ≠ 0) (hy : y ≠ 0) (hdx : D x = x) (hdy : D y = y * c)
    (r s : ℤ) :
    D (x ^ r * y ^ s) = x ^ r * y ^ s * ((r : L) + (s : L) * c) := by
  have hx' : D (x ^ r) = (r : L) * x ^ r := by
    rw [D.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, hdx, ← zpow_add_one₀ hx, sub_add_cancel]
  have hy' : D (y ^ s) = (s : L) * (y ^ s * c) := by
    rw [D.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, hdy, ← mul_assoc (y ^ (s-1)),
      ← zpow_add_one₀ hy, sub_add_cancel]
  rw [D.leibniz,hx',hy',smul_eq_mul,smul_eq_mul]
  ring

/-- Separate the eigenvalues of a derivation by successively applying
the operators D - j. No algebraic closure of the constants is needed. -/
private theorem separate_eigenvalues (D : Derivation ℚ L L)
    (S : Finset L) (f : L → L) (hD : ∀ i ∈ S, D i = 0)
    (hf : ∀ i ∈ S, D (f i) = f i * i) (hs : ∑ i ∈ S, f i = 0) :
    ∀ i ∈ S, f i = 0 := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j S hj ih =>
    let g (i : L) := f i * (i-j)
    have hS (i) (hi : i ∈ S) : i ∈ insert j S := mem_insert_of_mem hi
    have hd (i) (hi : i ∈ S) : D i = 0 := hD i (hS i hi)
    have hg (i) (hi : i ∈ S) : D (g i) = g i * i := by
      rw [show g i = _ from rfl, D.leibniz, D.map_sub, hd i hi, hD j (mem_insert_self _ _),
        hf i (hS i hi), smul_eq_mul, smul_eq_mul]
      ring
    have hsum : ∑ i ∈ S, g i = 0 := by
      have he : ∑ i ∈ insert j S, g i = D (∑ i ∈ insert j S, f i) -
          (∑ i ∈ insert j S, f i) * j := by
        rw [map_sum, sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun i hi => by rw [hf i hi]; exact mul_sub _ _ _
      rw [hs,D.map_zero,zero_mul,sub_zero,sum_insert hj,show g j = 0 by simp [g],zero_add] at he
      exact he
    have hzero (i) (hi : i ∈ S) : f i = 0 :=
      (mul_eq_zero.mp (ih g hd hg hsum i hi)).resolve_right
        (sub_ne_zero.mpr (fun h => hj (h ▸ hi)))
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [sum_insert hj, sum_eq_zero hzero, add_zero] at hs
    · exact hzero i hi

/-- Project the span of 1 and c to a rational direction, preserving all
equalities between the finitely supported monomial weights. -/
private theorem integer_projection (c : L) :
    ∃ r s : ℤ, r ≠ 0 ∧ ∀ i j : ℤ, (i : L) + (j : L) * c = 0 → r*i + s*j = 0 := by
  by_cases h : ∃ m n : ℤ, n ≠ 0 ∧ (m : L) + (n : L) * c = 0
  · obtain ⟨m,n,hn,hc⟩ := h
    refine ⟨n,-m,hn,fun i j hij => ?_⟩
    have hh : (n : L) * i + (- (m : L)) * j = 0 := by
      linear_combination (n : L) * hij - (j : L) * hc
    exact_mod_cast hh
  · refine ⟨1,0,one_ne_zero,fun i j hij => ?_⟩
    have hj : j = 0 := by_contra fun hne => h ⟨i,j,hne,hij⟩
    simpa [hj] using hij

private def eigenWeight (u w : Index q) (c : L) (v : Index q) : L :=
  (dotZ v u : L) + (dotZ v w : L) * c

theorem direction_of_constant_slope {u w : Index q} (hg : 0 < gramDetZ u w) (c : L) :
    ∃ b : Index q, b ≠ 0 ∧ ∀ v v' : Index q,
      (dotZ v u : L) + (dotZ v w : L) * c = (dotZ v' u : L) + (dotZ v' w : L) * c →
      dotZ v b = dotZ v' b := by
  obtain ⟨r,s,hr,hw⟩ := integer_projection c
  refine ⟨r • u + s • w,nonzero_combination hg r s hr, fun v v' h => ?_⟩
  have he := hw (dotZ v u - dotZ v' u) (dotZ v w - dotZ v' w) (by
    rw [Int.cast_sub, Int.cast_sub]
    linear_combination h)
  rw [dot_combination,dot_combination]
  linear_combination he

/-- When the logarithmic slope is constant, separate the vanishing
sum into its eigenspaces at the generic point. Each resulting Laurent
equation vanishes at the original point and survives a common translate. -/
theorem translate_of_constant_slope {K : Type} [Field K]
    (D : Derivation ℚ L L) {x y c : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdx : D x = x) (hdy : D y = y * c) (hdc : D c = 0)
    {u w a b : Index q} {α β : ℤ} (ha : a = α • u + β • w) (ξ : Kˣ)
    (hb : ∀ v v' : Index q,
      (dotZ v u : L) + (dotZ v w : L) * c = (dotZ v' u : L) + (dotZ v' w : L) * c →
      dotZ v b = dotZ v' b)
    (hspec : ∀ R : Laurent (Index q), planePoint u w hx hy R = 0 →
      planePoint u w (zpow_ne_zero α ξ.ne_zero) (zpow_ne_zero β ξ.ne_zero) R = 0)
    (P : Laurent (Index q)) (hP : planePoint u w hx hy P = 0) (t : Kˣ) :
    (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 := by
  classical
  let S := P.coeff.support
  let wt := eigenWeight u w c
  let T (i : L) := S.filter (fun v => wt v = i)
  let term (v : Index q) := AddMonoidAlgebra.single v (P.coeff v)
  let φ := planePoint u w hx hy
  let f (i : L) := ∑ v ∈ T i, φ (term v)
  have hd : ∀ i ∈ S.image wt, D i = 0 := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    change D ((dotZ v u : L) + (dotZ v w : L) * c) = 0
    rw [D.map_add,D.leibniz,D.map_intCast,D.map_intCast,hdc,smul_zero,smul_zero,
      add_zero,add_zero]
  have hf (i : L) (_ : i ∈ S.image wt) : D (f i) = f i * i := by
    dsimp only [f]
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun v hv => ?_
    have he : wt v = i := (mem_filter.mp hv).2
    dsimp only [φ,term]
    rw [planePoint_single, ← he, mul_assoc (P.coeff v : L), D.leibniz, D.map_intCast,
      smul_zero, add_zero, smul_eq_mul, log_weight D hx hy hdx hdy, ← mul_assoc]
    rfl
  have hs : ∑ i ∈ S.image wt, f i = 0 := by
    have he := sum_fiberwise_of_maps_to (s := S) (t := S.image wt) (g := wt)
      (fun v hv => mem_image_of_mem wt hv) (fun v => φ (term v))
    refine he.trans ?_
    rw [← map_sum]
    exact (congrArg φ (AddMonoidAlgebra.sum_coeff_single P)).trans hP
  have hfzero := separate_eigenvalues D _ f hd hf hs
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image wt) (g := wt)
    (fun v hv => mem_image_of_mem wt hv)]
  apply sum_eq_zero
  intro i hi
  obtain ⟨v₀,_,hv₀⟩ := mem_image.mp hi
  have hf0 := hfzero i hi
  dsimp only [f] at hf0
  rw [← map_sum] at hf0
  have hz := hspec _ hf0
  rw [map_sum] at hz
  have ht := congrArg (fun z : K => z * (t : K) ^ dotZ v₀ b) hz
  rw [sum_mul, zero_mul] at ht
  refine Eq.trans (sum_congr rfl fun v hv => ?_) ht
  have he : wt v = i := (mem_filter.mp hv).2
  rw [hb v v₀ (he.trans hv₀.symm)]
  exact congrArg (fun z : K => z * (t : K) ^ dotZ v₀ b)
    (section_at_point ha ξ v (P.coeff v)).symm

end Manuscript.D26
