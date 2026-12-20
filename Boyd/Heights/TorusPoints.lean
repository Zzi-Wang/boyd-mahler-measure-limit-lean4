module

public import Boyd.Heights.ExponentGaps
public import Boyd.Relations.MonomialDirections
public import Boyd.Specialization.LowRank
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open Finset

noncomputable section
namespace Manuscript.D26

open Manuscript.D23

/-- A vanishing sum can be partitioned into minimal nonempty vanishing blocks. -/
theorem exists_minimal_vanishing_blocks {I K : Type*} [DecidableEq I] [AddCommGroup K] (f : I → K)
    (S : Finset I) (hs : ∑ x ∈ S, f x = 0) :
    ∃ blocks : Finset (Finset I), blocks.biUnion id = S ∧
      (blocks : Set (Finset I)).PairwiseDisjoint id ∧
      (∀ T ∈ blocks, T.Nonempty ∧ ∑ x ∈ T, f x = 0 ∧
        ∀ U : Finset I, U ⊂ T → U.Nonempty → ∑ x ∈ U, f x ≠ 0) := by
  classical
  revert hs
  refine Finset.strongInductionOn S fun S ih hs => ?_
  by_cases he : S = ∅
  · subst S
    exact ⟨∅, by simp⟩
  by_cases hmin : ∀ T : Finset I, T ⊂ S → T.Nonempty → ∑ x ∈ T, f x ≠ 0
  · refine ⟨{S}, by simp, by simp, ?_⟩
    simpa using ⟨Finset.ne_empty_iff_nonempty.mp he, hs, hmin⟩
  push Not at hmin
  obtain ⟨T, hT, hTne, hTz⟩ := hmin
  have hrest : S \ T ⊂ S := Finset.sdiff_ssubset hT.subset hTne
  have hzrest : ∑ x ∈ S \ T, f x = 0 := by
    have hu := Finset.sum_sdiff hT.subset (f := f)
    simpa only [hTz, add_zero, hs] using hu
  obtain ⟨A, hA, hAd, hAp⟩ := ih T hT hTz
  obtain ⟨B, hB, hBd, hBp⟩ := ih (S \ T) hrest hzrest
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · rw [Finset.union_biUnion, hA, hB, Finset.union_sdiff_of_subset hT.subset]
  · rw [Finset.coe_union]
    refine hAd.union hBd fun i hi j hj _ => ?_
    apply Finset.disjoint_sdiff.mono
    · exact hA ▸ Finset.subset_biUnion_of_mem id hi
    · exact hB ▸ Finset.subset_biUnion_of_mem id hj
  · intro C hC
    rcases Finset.mem_union.mp hC with h | h
    · exact hAp C h
    · exact hBp C h

/-- A fixed spanning family of integer characters with bounded heights
controls the height of every original coordinate of a one-parameter point. -/
theorem coordinate_heights_of_spanning_characters {q : ℕ} (S : Set (Index q))
    (hspan : Submodule.span ℚ (toRat '' S) = ⊤) {B : ℝ} (hB : 0 ≤ B) :
    ∃ H > 0, ∀ (K : Type) [Field K] [NumberField K] (ξ : K) (a : Index q),
      (∀ v ∈ S, weilHeight (ξ ^ dotZ v a) ≤ B) →
      ∀ i : Fin q, weilHeight (ξ ^ ofLex a i) ≤ H := by
  let bound (x : Fin q → ℚ) :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (ξ : K) (a : Index q),
      (∀ v ∈ S, weilHeight (ξ ^ dotZ v a) ≤ B) →
      |(rationalWeight (exponentHom a) x : ℝ)| * weilHeight ξ ≤ C
  have hb (x : Fin q → ℚ) (hx : x ∈ Submodule.span ℚ (toRat '' S)) : bound x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      refine ⟨B, hB, fun K _ _ ξ a ha => ?_⟩
      rw [rationalWeight_toRat, Rat.cast_intCast, ← weilHeight_zpow]
      exact ha v hv
    | zero => exact ⟨0, le_rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨Cx, hx0, hxb⟩ := hx
      obtain ⟨Cy, hy0, hyb⟩ := hy
      refine ⟨Cx + Cy, add_nonneg hx0 hy0, fun K _ _ ξ a ha => ?_⟩
      rw [map_add, Rat.cast_add]
      have h := mul_le_mul_of_nonneg_right
        (abs_add_le (rationalWeight (exponentHom a) x : ℝ)
          (rationalWeight (exponentHom a) y : ℝ)) (weilHeight_nonneg ξ)
      rw [add_mul] at h
      exact h.trans (add_le_add (hxb K ξ a ha) (hyb K ξ a ha))
    | smul r x _ hx =>
      obtain ⟨Cx, hx0, hxb⟩ := hx
      refine ⟨|(r : ℝ)| * Cx, mul_nonneg (abs_nonneg _) hx0, fun K _ _ ξ a ha => ?_⟩
      rw [map_smul, smul_eq_mul, Rat.cast_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hxb K ξ a ha) (abs_nonneg _)
  have he (i : Fin q) : bound (toRat (toLex (Pi.single i 1))) :=
    hb _ (hspan.symm ▸ Submodule.mem_top)
  choose C hC hCi using he
  have hsum₀ : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1 + ∑ i, C i, by linarith, ?_⟩
  intro K _ _ ξ a ha i
  have hi := hCi i K ξ a ha
  rw [rationalWeight_toRat, exponentHom_of_basis, Rat.cast_intCast, ← weilHeight_zpow] at hi
  have hsum : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  linarith only [hi, hsum]

private theorem block_character_height_le {K : Type*} [Field K] [NumberField K]
    {q : ℕ} {ξ : K} (hξ : ξ ≠ 0) (a : Index q) (T : Finset (Index q)) (c : Index q → ℤ)
    (hinj : Set.InjOn (exponentHom a) T) {C : ℝ} (hC : 1 ≤ C)
    (hlen : ∑ v ∈ T, |(c v : ℝ)| ≤ C)
    (hzero : ∑ v ∈ T, (c v : K) * ξ ^ dotZ v a = 0)
    (hn : ∀ U : Finset (Index q), U ⊂ T → U.Nonempty →
      ∑ v ∈ U, (c v : K) * ξ ^ dotZ v a ≠ 0)
    {x y : Index q} (hx : x ∈ T) (hy : y ∈ T) :
    weilHeight (ξ ^ dotZ (x - y) a) ≤ (T.card - 1 : ℕ) * Real.log C := by
  classical
  let e := exponentHom a
  let S := T.image e
  let g : ℤ → Index q := Function.invFunOn e T
  have hg (v : Index q) (hv : v ∈ T) : g (e v) = v := hinj.leftInvOn_invFunOn hv
  let d (n : ℤ) := c (g n)
  have hlenS : ∑ n ∈ S, |(d n : ℝ)| ≤ C := by
    rw [show S = T.image e from rfl, Finset.sum_image (fun _ hi _ hj h => hinj hi hj h)]
    refine (le_of_eq (Finset.sum_congr rfl (fun v hv => ?_))).trans hlen
    change |(c (g (e v)) : ℝ)| = |(c v : ℝ)|
    rw [hg v hv]
  have liftSum (A : Finset (Index q)) (hA : A ⊆ T) :
      (∑ n ∈ A.image e, (d n : K) * ξ ^ n) = ∑ v ∈ A, (c v : K) * ξ ^ dotZ v a := by
    rw [Finset.sum_image (fun _ hi _ hj h => hinj (hA hi) (hA hj) h)]
    exact Finset.sum_congr rfl (fun v hv => by rw [show d (e v) = c v from congrArg c (hg v (hA hv))]; rfl)
  have hzeroS : ∑ n ∈ S, (d n : K) * ξ ^ n = 0 :=
    (liftSum T (fun _ hv => hv)).trans hzero
  have hnS (U : Finset ℤ) (hU : U ⊂ S) (hUn : U.Nonempty) :
      ∑ n ∈ U, (d n : K) * ξ ^ n ≠ 0 := by
    let A := T.filter (fun v => e v ∈ U)
    have him : A.image e = U := by
      ext n
      constructor
      · rintro hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
        exact (Finset.mem_filter.mp hv).2
      · intro hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hU.subset hn)
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hn⟩, rfl⟩
    have hAs : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => hU.ne (him.symm.trans (congrArg (Finset.image e) he))⟩
    have hAn : A.Nonempty := (Finset.image_nonempty.mp (him.symm ▸ hUn))
    rw [← him, liftSum A hAs.subset]
    exact hn A hAs hAn
  have hewidth := exponent_difference_mul_height_le hξ S d hC hlenS hzeroS hnS
    (Finset.mem_image_of_mem e hx) (Finset.mem_image_of_mem e hy)
  have hcS : S.card = T.card := Finset.card_image_of_injOn hinj
  rw [hcS] at hewidth
  rw [weilHeight_zpow]
  change (|(e (x - y))| : ℝ) * weilHeight ξ ≤ _
  rw [map_sub]
  simpa only [Int.cast_abs] using hewidth

/-- The character differences contributed by the minimal vanishing blocks. -/
def blockDifferences {q : ℕ} (blocks : Finset (Finset (Index q))) : Set (Index q) :=
  {v | ∃ T ∈ blocks, ∃ x ∈ T, ∃ y ∈ T, v = x - y}

/-- A proper rational span has a nonzero integral annihilator. -/
theorem exists_integer_annihilator {q : ℕ} (S : Set (Index q))
    (hspan : Submodule.span ℚ (toRat '' S) ≠ ⊤) :
    ∃ b : Index q, b ≠ 0 ∧ ∀ v ∈ S, dotZ v b = 0 := by
  classical
  let W := Submodule.span ℚ (toRat '' S)
  have hex : ∃ x : Fin q → ℚ, x ∉ W := by
    by_contra! h
    exact hspan (Submodule.eq_top_iff'.mpr h)
  obtain ⟨x, hx⟩ := hex
  have hφ := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W x).not.mpr hx
  push Not at hφ
  obtain ⟨φ, hφW, hφx⟩ := hφ
  let r (i : Fin q) : ℚ := φ (Pi.single i 1)
  have hφsum (w : Fin q → ℚ) : φ w = ∑ i, w i * r i := by
    have he : w = ∑ i : Fin q, w i • Pi.single i 1 := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [he]
    simp only [map_sum, map_smul, smul_eq_mul, r]
  let D := ∏ i : Fin q, (r i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (r i).pos)
  let b : Index q := toLex (fun i => (r i).num * ((D / (r i).den : ℕ) : ℤ))
  have hcast (i : Fin q) : (ofLex b i : ℚ) = (D : ℚ) * r i := by
    have hdvd : (r i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hcancel : ((D / (r i).den : ℕ) : ℚ) * ((r i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden : ((r i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r i).pos.ne'
    change (((r i).num * ((D / (r i).den : ℕ) : ℤ) : ℤ) : ℚ) = _
    simp only [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (r i), ← mul_div_assoc]
    apply (eq_div_iff hden).mpr
    calc
      _ = ((r i).num : ℚ) * (((D / (r i).den : ℕ) : ℚ) * ((r i).den : ℚ)) := by ring
      _ = _ := by rw [hcancel, mul_comm]
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨b, ?_, ?_⟩
  · intro hz
    have hr (i : Fin q) : r i = 0 := by
      have hi := hcast i
      rw [hz, ofLex_zero, Pi.zero_apply, Int.cast_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hDq
    apply hφx
    rw [hφsum]
    simp [hr]
  · intro v hv
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφW (toRat v)
      (Submodule.subset_span ⟨v, hv, rfl⟩)
    have hh : (dotZ v b : ℚ) = (D : ℚ) * φ (toRat v) := by
      rw [hφsum, Finset.mul_sum]
      push_cast [dotZ]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcast, toRat]
      ring
    rw [hz, mul_zero] at hh
    exact_mod_cast hh

/-- A direction annihilating every block difference preserves the vanishing
sum along the corresponding one-parameter translate. -/
theorem translated_block_sum_eq_zero {K : Type*} [Field K] {q : ℕ}
    (P : Laurent (Index q)) (a b : Index q) (ξ t : Kˣ)
    (blocks : Finset (Finset (Index q))) (hS : blocks.biUnion id = P.coeff.support)
    (hdisj : (blocks : Set (Finset (Index q))).PairwiseDisjoint id)
    (hn : ∀ T ∈ blocks, T.Nonempty ∧
      ∑ v ∈ T, (P.coeff v : K) * (ξ : K) ^ dotZ v a = 0)
    (hb : ∀ v ∈ blockDifferences blocks, dotZ v b = 0) :
    ∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b = 0 := by
  classical
  rw [← hS, Finset.sum_biUnion hdisj]
  apply Finset.sum_eq_zero
  intro T hT
  obtain ⟨⟨x, hx⟩, hz⟩ := hn T hT
  have hconst (v : Index q) (hv : v ∈ T) : dotZ v b = dotZ x b := by
    have h := hb (v - x) ⟨T, hT, v, hv, x, hx, rfl⟩
    change exponentHom b (v - x) = 0 at h
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  calc
    _ = ∑ v ∈ T, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ x b :=
      Finset.sum_congr rfl (fun v hv => by rw [hconst v hv])
    _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]

/-- The sparse height estimate for a fixed family of spanning blocks, obtained
by applying the product formula to each gap and then taking the span. -/
theorem height_bound_of_spanning_blocks {q : ℕ} (blocks : Finset (Finset (Index q)))
    (hspan : Submodule.span ℚ (toRat '' blockDifferences blocks) = ⊤)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ H > 0, ∀ (K : Type) [Field K] [NumberField K] (ξ : K) (a : Index q),
      ξ ≠ 0 → ∀ c : Finset (Index q) → Index q → ℤ,
      (∀ T ∈ blocks, Set.InjOn (exponentHom a) T ∧
        (∑ v ∈ T, |(c T v : ℝ)|) ≤ C ∧
        (∑ v ∈ T, (c T v : K) * ξ ^ dotZ v a) = 0 ∧
        ∀ U : Finset (Index q), U ⊂ T → U.Nonempty →
          ∑ v ∈ U, (c T v : K) * ξ ^ dotZ v a ≠ 0) →
      ∀ i : Fin q, weilHeight (ξ ^ ofLex a i) ≤ H := by
  classical
  let N := blocks.sup Finset.card
  have hB : (0 : ℝ) ≤ (N : ℝ) * Real.log C :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC)
  obtain ⟨H, hH, hb⟩ := coordinate_heights_of_spanning_characters _ hspan hB
  refine ⟨H, hH, fun K _ _ ξ a hξ c h => hb K ξ a ?_⟩
  intro v hv
  obtain ⟨T, hT, x, hx, y, hy, rfl⟩ := hv
  obtain ⟨hinj, hlen, hz, hn⟩ := h T hT
  have hheight := block_character_height_le hξ a T (c T) hinj hC hlen hz hn hx hy
  have hN : T.card ≤ N := Finset.le_sup hT
  refine hheight.trans ?_
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast ((Nat.sub_le T.card 1).trans hN)) (Real.log_nonneg hC)

/-- A common zero with separately injective exponent maps either has bounded
coordinate heights or belongs to a one-parameter translate entirely contained
in the common zero set. The height bound depends only on the two polynomials. -/
theorem height_bound_or_translated_common_zeros {q : ℕ} (P Q : Laurent (Index q)) :
    ∃ H > 0, ∀ (K : Type) [Field K] [NumberField K] (ξ : Kˣ) (a : Index q),
      Set.InjOn (exponentHom a) P.coeff.support → Set.InjOn (exponentHom a) Q.coeff.support →
      evalMonomialSpecialization a ξ P = 0 → evalMonomialSpecialization a ξ Q = 0 →
      (∀ i : Fin q, weilHeight ((ξ : K) ^ ofLex a i) ≤ H) ∨
        ∃ b : Index q, b ≠ 0 ∧ ∀ t : Kˣ,
          (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 ∧
          (∑ v ∈ Q.coeff.support, (Q.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 := by
  classical
  let ℓ (F : Laurent (Index q)) := ∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)|
  have hℓ (F : Laurent (Index q)) : 0 ≤ ℓ F := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let C := 1 + ℓ P + ℓ Q
  have hC : 1 ≤ C := by linarith only [hℓ P, hℓ Q]
  have hexBound : ∀ blocks : Finset (Finset (Index q)), ∃ H > 0,
      Submodule.span ℚ (toRat '' blockDifferences blocks) = ⊤ →
      ∀ (K : Type) [Field K] [NumberField K] (ξ : K) (a : Index q),
        ξ ≠ 0 → ∀ c : Finset (Index q) → Index q → ℤ,
        (∀ T ∈ blocks, Set.InjOn (exponentHom a) T ∧
          (∑ v ∈ T, |(c T v : ℝ)|) ≤ C ∧
          (∑ v ∈ T, (c T v : K) * ξ ^ dotZ v a) = 0 ∧
          ∀ U : Finset (Index q), U ⊂ T → U.Nonempty →
            ∑ v ∈ U, (c T v : K) * ξ ^ dotZ v a ≠ 0) →
        ∀ i : Fin q, weilHeight (ξ ^ ofLex a i) ≤ H := by
    intro blocks
    by_cases hspan : Submodule.span ℚ (toRat '' blockDifferences blocks) = ⊤
    · obtain ⟨H, hH, h⟩ := height_bound_of_spanning_blocks blocks hspan hC
      exact ⟨H, hH, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (hspan h).elim⟩
  choose H hH hbound using hexBound
  let possible := (P.coeff.support ∪ Q.coeff.support).powerset.powerset
  let G := 1 + ∑ cs ∈ possible, H cs
  have hG : 0 < G := by
    have hs : 0 ≤ ∑ cs ∈ possible, H cs := Finset.sum_nonneg (fun cs _ => (hH cs).le)
    linarith only [hs, show G = 1 + ∑ cs ∈ possible, H cs from rfl]
  refine ⟨G, hG, fun K _ _ ξ a hPi hQi hP hQ => ?_⟩
  rw [evalMonomialSpecialization_eq_sum] at hP hQ
  obtain ⟨A, hA, hAd, hAp⟩ := exists_minimal_vanishing_blocks
    (fun v => (P.coeff v : K) * (ξ : K) ^ dotZ v a) P.coeff.support hP
  obtain ⟨B, hB, hBd, hBp⟩ := exists_minimal_vanishing_blocks
    (fun v => (Q.coeff v : K) * (ξ : K) ^ dotZ v a) Q.coeff.support hQ
  let blocks := A ∪ B
  have hsubset {F : Laurent (Index q)} {cs : Finset (Finset (Index q))}
      (he : cs.biUnion id = F.coeff.support) {T : Finset (Index q)} (hT : T ∈ cs) :
      T ⊆ F.coeff.support := he ▸ Finset.subset_biUnion_of_mem id hT
  by_cases hspan : Submodule.span ℚ (toRat '' blockDifferences blocks) = ⊤
  · left
    let c (T : Finset (Index q)) (v : Index q) := if T ∈ A then P.coeff v else Q.coeff v
    have hd (T : Finset (Index q)) (hT : T ∈ blocks) :
        Set.InjOn (exponentHom a) T ∧
          (∑ v ∈ T, |(c T v : ℝ)|) ≤ C ∧
          (∑ v ∈ T, (c T v : K) * (ξ : K) ^ dotZ v a) = 0 ∧
          ∀ U ⊂ T, U.Nonempty → ∑ v ∈ U, (c T v : K) * (ξ : K) ^ dotZ v a ≠ 0 := by
      by_cases ht : T ∈ A
      · have hs := hsubset hA ht
        have hl : (∑ v ∈ T, |(P.coeff v : ℝ)|) ≤ ℓ P :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
        simpa only [c, ht, ite_true] using
          ⟨hPi.mono hs, hl.trans (show ℓ P ≤ C by dsimp [C]; linarith only [hℓ Q]),
            (hAp T ht).2⟩
      · have ht' : T ∈ B := (Finset.mem_union.mp hT).resolve_left ht
        have hs := hsubset hB ht'
        have hl : (∑ v ∈ T, |(Q.coeff v : ℝ)|) ≤ ℓ Q :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
        simpa only [c, ht, ite_false] using
          ⟨hQi.mono hs, hl.trans (show ℓ Q ≤ C by dsimp [C]; linarith only [hℓ P]),
            (hBp T ht').2⟩
    have hin : blocks ∈ possible := by
      rw [Finset.mem_powerset]
      intro T hT
      rw [Finset.mem_powerset]
      rcases Finset.mem_union.mp hT with h | h
      · exact (hsubset hA h).trans Finset.subset_union_left
      · exact (hsubset hB h).trans Finset.subset_union_right
    have hle : H blocks ≤ ∑ cs ∈ possible, H cs :=
      Finset.single_le_sum (fun cs _ => (hH cs).le) hin
    exact fun i => (hbound blocks hspan K ξ a ξ.ne_zero c hd i).trans (by dsimp [G]; linarith)
  · right
    obtain ⟨b, hb, hann⟩ := exists_integer_annihilator (blockDifferences blocks) hspan
    refine ⟨b, hb, fun t => ⟨?_, ?_⟩⟩
    · apply translated_block_sum_eq_zero P a b ξ t A hA hAd (fun T hT =>
        ⟨(hAp T hT).1, (hAp T hT).2.1⟩)
      rintro v ⟨T, hT, x, hx, y, hy, rfl⟩
      exact hann (x - y) ⟨T, Finset.mem_union_left _ hT, x, hx, y, hy, rfl⟩
    · apply translated_block_sum_eq_zero Q a b ξ t B hB hBd (fun T hT =>
        ⟨(hBp T hT).1, (hBp T hT).2.1⟩)
      rintro v ⟨T, hT, x, hx, y, hy, rfl⟩
      exact hann (x - y) ⟨T, Finset.mem_union_right _ hT, x, hx, y, hy, rfl⟩

end Manuscript.D26
