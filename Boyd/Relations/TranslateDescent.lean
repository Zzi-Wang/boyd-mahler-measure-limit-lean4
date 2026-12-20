module

public import Boyd.Relations.SliceEquations
public import Boyd.Heights.TorusPoints
public import Boyd.Relations.PlaneSections

@[expose] public section

noncomputable section
namespace Manuscript.D26

open Manuscript.D23 FirstLimit

variable {m : ℕ}

/-- Exceptional relations for a single pair in a fixed lattice. -/
def PairRelations {q : ℕ} (P Q : Laurent (Index q)) : Prop :=
  ∃ B : Finset (Index q), (∀ v ∈ B, v ≠ 0) ∧
    ∀ (ψ : Index q →+ ℤ) (z : ℂˣ), ¬ IsOfFinOrder (z : ℂ) →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (AddMonoidAlgebra.mapDomain ψ P) = 0 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (AddMonoidAlgebra.mapDomain ψ Q) = 0 →
      ∃ v ∈ B, ψ v = 0

private def sliceInclusion (E : Index (m + 1) ≃+ Index (m + 1)) : Index m →+ Index (m + 1) :=
  E.symm.toAddMonoidHom.comp consIdx_zero_hom

private theorem slice_eval_zero (E : Index (m + 1) ≃+ Index (m + 1))
    (P : Laurent (Index (m + 1))) (T : Finset (Index (m + 1))) (a : Index (m + 1)) (z : ℂˣ)
    (hk : ∃ k : ℤ, ∀ v ∈ T, headIdx (E v) = k)
    (hz : ∑ v ∈ T, (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a = 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
      (AddMonoidAlgebra.mapDomain ((exponentHom a).comp (sliceInclusion E))
        (sliceEquation E P T)) = 0 := by
  obtain ⟨k, hk⟩ := hk
  let ψ := (exponentHom a).comp E.symm.toAddMonoidHom
  let ev := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z).comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ ψ)
  have hu : IsUnit (AddMonoidAlgebra.single (consIdx k (0 : Index m)) (1 : ℤ)) :=
    FirstLimit.single_pm_isUnit (Or.inl rfl) _
  have h : ev (liftY (sliceEquation E P T)) = 0 := by
    apply (mul_eq_zero.mp (show ev (AddMonoidAlgebra.single (consIdx k (0 : Index m)) 1) *
      ev (liftY (sliceEquation E P T)) = 0 from ?_)).resolve_left (hu.map ev).ne_zero
    rw [← map_mul, reconstruct_slice E P T k hk, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro v _
    change LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
      (AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single (E v) (P.coeff v))) = _
    rw [AddMonoidAlgebra.mapDomain_single, LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
    have he : ψ (E v) = dotZ v a := by
      change exponentHom a (E.symm (E v)) = _
      rw [E.symm_apply_apply]
      rfl
    rw [he]
    rfl
  change LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
    (AddMonoidAlgebra.mapDomainRingHom ℤ (ψ.comp consIdx_zero_hom) (sliceEquation E P T)) = 0
  rw [AddMonoidAlgebra.mapDomainRingHom_comp]
  exact h

/-- Descend one coordinate for a fixed pair of block decompositions with
proper difference span. The relation set is chosen before the point. -/
theorem finite_relations_of_proper_blocks
    (ih : ∀ f g : Laurent (Index m), f ≠ 0 → g ≠ 0 → IsRelPrime f g → PairRelations f g)
    {P Q : Laurent (Index (m + 1))} (hPQ : IsRelPrime P Q)
    (A B : Finset (Finset (Index (m + 1))))
    (hA : A.biUnion id = P.coeff.support) (hB : B.biUnion id = Q.coeff.support)
    (hdA : (A : Set (Finset (Index (m + 1)))).PairwiseDisjoint id) (hdB : (B : Set (Finset (Index (m + 1)))).PairwiseDisjoint id)
    (hspan : Submodule.span ℚ (toRat '' blockDifferences (A ∪ B)) ≠ ⊤) :
    ∃ S : Finset (Index (m + 1)), (∀ v ∈ S, v ≠ 0) ∧
      ∀ (a : Index (m + 1)) (z : ℂˣ), ¬ IsOfFinOrder (z : ℂ) →
        (∀ T ∈ A, ∑ v ∈ T, (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a = 0) →
        (∀ T ∈ B, ∑ v ∈ T, (Q.coeff v : ℂ) * (z : ℂ) ^ dotZ v a = 0) →
        ∃ v ∈ S, exponentHom a v = 0 := by
  classical
  obtain ⟨b, hb, hann⟩ := exists_integer_annihilator _ hspan
  obtain ⟨d, w, hd, hw, hbw⟩ := make_primitive (show ofLex b ≠ 0 from
    fun h => hb (ofLex.injective h))
  obtain ⟨E, hE⟩ := extend_primitive_weight hw
  have hscale (v : Index (m + 1)) : d * headIdx (E v) = dotZ v b := by
    rw [headIdx, hE, Finset.mul_sum, dotZ]
    apply Finset.sum_congr rfl
    intro i _
    rw [hbw]
    ring
  have hk (T) (ht : T ∈ A ∪ B) : ∃ k : ℤ, ∀ v ∈ T, headIdx (E v) = k := by
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx⟩ := hne
      refine ⟨headIdx (E x), fun v hv => mul_left_cancel₀ hd.ne' ?_⟩
      rw [hscale, hscale]
      have h := hann (v - x) ⟨T, ht, v, hv, x, hx, rfl⟩
      change exponentHom b (v - x) = 0 at h
      rw [map_sub] at h
      exact sub_eq_zero.mp h
    · exact ⟨0, fun v hv => (hne ⟨v, hv⟩).elim⟩
  obtain ⟨f, g, hf, hg, hfg, hker⟩ := coprime_equations_of_slices E hPQ A B hA hB hdA hdB hk
  obtain ⟨S, hS, hrel⟩ := ih f g hf hg hfg
  refine ⟨S.image (sliceInclusion E), ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    intro hz
    change E.symm (consIdx 0 u) = 0 at hz
    have h := E.symm.injective (hz.trans E.symm.map_zero.symm)
    have ht := congrArg tailIdx h
    rw [tailIdx_consIdx] at ht
    exact hS u hu ht
  · intro a z hnt hP hQ
    let ψ := (exponentHom a).comp (sliceInclusion E)
    let φ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z).comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ ψ)
    obtain ⟨h1, h2⟩ := hker ℂ φ
      (fun T ht => slice_eval_zero E P T a z (hk T (Finset.mem_union_left _ ht)) (hP T ht))
      (fun T ht => slice_eval_zero E Q T a z (hk T (Finset.mem_union_right _ ht)) (hQ T ht))
    obtain ⟨u, hu, hψ⟩ := hrel ψ z hnt h1 h2
    exact ⟨sliceInclusion E u, Finset.mem_image_of_mem _ hu, hψ⟩

/-- The vanishing blocks available for a fixed polynomial depend only on
its finite support. -/
def blockFamilies {q : ℕ} (P : Laurent (Index q)) :=
  P.coeff.support.powerset.powerset

theorem mem_blockFamilies {q : ℕ} {P : Laurent (Index q)} {A : Finset (Finset (Index q))}
    (hA : A.biUnion id = P.coeff.support) : A ∈ blockFamilies P := by
  apply Finset.mem_powerset.mpr
  intro T ht
  apply Finset.mem_powerset.mpr
  rw [← hA]
  exact Finset.subset_biUnion_of_mem id ht

def VanishingBlocks {q : ℕ} (P : Laurent (Index q)) (a : Index q) (z : ℂˣ)
    (A : Finset (Finset (Index q))) : Prop :=
  A.biUnion id = P.coeff.support ∧ (A : Set (Finset (Index q))).PairwiseDisjoint id ∧
  ∀ T ∈ A, ∑ v ∈ T, (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a = 0

theorem finite_relations_all_proper_blocks
    (ih : ∀ f g : Laurent (Index m), f ≠ 0 → g ≠ 0 → IsRelPrime f g → PairRelations f g)
    {P Q : Laurent (Index (m + 1))} (hPQ : IsRelPrime P Q) :
    ∃ S : Finset (Index (m + 1)), (∀ v ∈ S, v ≠ 0) ∧
      ∀ (a : Index (m + 1)) (z : ℂˣ), ¬ IsOfFinOrder (z : ℂ) →
        ∀ A B, VanishingBlocks P a z A → VanishingBlocks Q a z B →
        Submodule.span ℚ (toRat '' blockDifferences (A ∪ B)) ≠ ⊤ →
        ∃ v ∈ S, exponentHom a v = 0 := by
  classical
  let cases := (blockFamilies P).product (blockFamilies Q)
  have each (c : ↥cases) :
      ∃ S : Finset (Index (m + 1)), (∀ v ∈ S, v ≠ 0) ∧
        ∀ (a : Index (m + 1)) (z : ℂˣ), ¬ IsOfFinOrder (z : ℂ) →
          VanishingBlocks P a z c.val.1 → VanishingBlocks Q a z c.val.2 →
          Submodule.span ℚ (toRat '' blockDifferences (c.val.1 ∪ c.val.2)) ≠ ⊤ →
          ∃ v ∈ S, exponentHom a v = 0 := by
    by_cases hex : ∃ a z, VanishingBlocks P a z c.val.1 ∧ VanishingBlocks Q a z c.val.2 ∧
        Submodule.span ℚ (toRat '' blockDifferences (c.val.1 ∪ c.val.2)) ≠ ⊤
    · obtain ⟨_, _, hA, hB, hs⟩ := hex
      obtain ⟨S, hn, hr⟩ := finite_relations_of_proper_blocks ih hPQ _ _
        hA.1 hB.1 hA.2.1 hB.2.1 hs
      exact ⟨S, hn, fun a z hz ha hb _ => hr a z hz ha.2.2 hb.2.2⟩
    · exact ⟨∅, by simp, fun a z _ ha hb hs => (hex ⟨a, z, ha, hb, hs⟩).elim⟩
  choose S hn hr using each
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hv
    exact hn c v hc
  · intro a z hz A B ha hb hs
    let c : ↥cases := ⟨(A, B), Finset.mem_product.mpr
      ⟨mem_blockFamilies ha.1, mem_blockFamilies hb.1⟩⟩
    obtain ⟨v, hv, he⟩ := hr c a z hz ha hb hs
    exact ⟨v, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hv⟩, he⟩

private theorem separate_powers (u : ℂˣ) (hu : ¬ IsOfFinOrder u) (S : Finset ℤ) (c : ℤ → ℂ)
    (h : ∀ n : ℕ, ∑ i ∈ S, c i * ((u ^ n : ℂˣ) : ℂ) ^ i = 0) :
    ∀ i ∈ S, c i = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j S hj ih =>
    let d (i : ℤ) := c i * ((u : ℂ) ^ i - (u : ℂ) ^ j)
    have hd (n : ℕ) : ∑ i ∈ S, d i * ((u ^ n : ℂˣ) : ℂ) ^ i = 0 := by
      let t := u ^ n
      have he : ∑ i ∈ insert j S, d i * (t : ℂ) ^ i =
          (∑ i ∈ insert j S, c i * ((u * t : ℂˣ) : ℂ) ^ i) -
          (u : ℂ) ^ j * ∑ i ∈ insert j S, c i * (t : ℂ) ^ i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Units.val_mul, mul_zpow]
        unfold d
        ring
      rw [show u * t = u ^ (n + 1) from (pow_succ' u n).symm, h (n + 1),
        show t = u ^ n from rfl, h n, mul_zero, sub_zero, Finset.sum_insert hj,
        show d j = 0 by simp [d], zero_mul, zero_add] at he
      exact he
    have hc (i : ℤ) (hi : i ∈ S) : c i = 0 := by
      have hne : (u : ℂ) ^ i ≠ (u : ℂ) ^ j := by
        intro he
        have hpow : u ^ i = u ^ j := Units.ext (by simpa only [Units.val_zpow_eq_zpow_val] using he)
        exact hj ((injective_zpow_iff_not_isOfFinOrder.mpr hu hpow) ▸ hi)
      exact (mul_eq_zero.mp (ih d hd i hi)).resolve_right (sub_ne_zero.mpr hne)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · have he := h 0
      rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun k hk => by rw [hc k hk, zero_mul])] at he
      simpa using he
    · exact hc i hmem

private theorem blocks_of_translate {q : ℕ} (P : Laurent (Index q)) (a b : Index q) (z : ℂˣ)
    (hnt : ¬ IsOfFinOrder z) (h : ∀ n : ℕ, ∑ v ∈ P.coeff.support,
      (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a * ((z ^ n : ℂˣ) : ℂ) ^ dotZ v b = 0) :
    ∃ A, VanishingBlocks P a z A ∧ ∀ v ∈ blockDifferences A, exponentHom b v = 0 := by
  classical
  let S := P.coeff.support
  let w := exponentHom b
  let T (i : ℤ) := S.filter (fun v => w v = i)
  let A := (S.image w).image T
  let c (i : ℤ) := ∑ v ∈ T i, (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a
  have hz (n : ℕ) : ∑ i ∈ S.image w, c i * ((z ^ n : ℂˣ) : ℂ) ^ i = 0 := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image w)
      (g := w) (fun v hv => Finset.mem_image_of_mem w hv)
      (fun v => (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a * ((z ^ n : ℂˣ) : ℂ) ^ dotZ v b)
    refine Eq.trans ?_ (hf.trans (h n))
    apply Finset.sum_congr rfl
    intro i _
    rw [show c i = _ from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have he : dotZ v b = i := (Finset.mem_filter.mp hv).2
    rw [he]
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [A, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hv⟩
      exact (Finset.mem_filter.mp hv).1
    · intro hv
      exact ⟨T (w v), ⟨w v, ⟨v, hv, rfl⟩, rfl⟩, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  · intro X hx Y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mpr fun v hv hw => hne (congrArg T
      ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2))
  · intro X hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact separate_powers z hnt _ c hz i hi
  · rintro _ ⟨X, hx, v, hv, u, hu, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [map_sub]
    exact sub_eq_zero.mpr ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hu).2.symm)

/-- A single finite list works for all translates through a specialized
point, including translates whose directions vary with the point. -/
theorem finite_relations_of_common_translate
    (ih : ∀ f g : Laurent (Index m), f ≠ 0 → g ≠ 0 → IsRelPrime f g → PairRelations f g)
    {P Q : Laurent (Index (m + 1))} (hPQ : IsRelPrime P Q) :
    ∃ S : Finset (Index (m + 1)), (∀ v ∈ S, v ≠ 0) ∧
      ∀ (a : Index (m + 1)) (z : ℂˣ), ¬ IsOfFinOrder (z : ℂ) →
      ∀ b : Index (m + 1), b ≠ 0 →
      (∀ n : ℕ,
        (∑ v ∈ P.coeff.support, (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a * ((z ^ n : ℂˣ) : ℂ) ^ dotZ v b) = 0 ∧
        (∑ v ∈ Q.coeff.support, (Q.coeff v : ℂ) * (z : ℂ) ^ dotZ v a * ((z ^ n : ℂˣ) : ℂ) ^ dotZ v b) = 0) →
      ∃ v ∈ S, exponentHom a v = 0 := by
  obtain ⟨S, hn, hr⟩ := finite_relations_all_proper_blocks ih hPQ
  refine ⟨S, hn, fun a z hz b hb ht => ?_⟩
  have hzu : ¬ IsOfFinOrder z := by
    intro h
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact hz (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val he⟩)
  obtain ⟨A, hA, ha⟩ := blocks_of_translate P a b z hzu (fun t => (ht t).1)
  obtain ⟨B, hB, hq⟩ := blocks_of_translate Q a b z hzu (fun t => (ht t).2)
  apply hr a z hz A B hA hB
  intro he
  have hker : Submodule.span ℚ (toRat '' blockDifferences (A ∪ B)) ≤
      LinearMap.ker (rationalWeight (exponentHom b)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, rationalWeight_toRat]
    obtain ⟨T, ht, x, hx, y, hy, rfl⟩ := hv
    rcases Finset.mem_union.mp ht with h | h
    · rw [ha _ ⟨T, h, x, hx, y, hy, rfl⟩, Int.cast_zero]
    · rw [hq _ ⟨T, h, x, hx, y, hy, rfl⟩, Int.cast_zero]
  rw [he] at hker
  apply hb
  apply ofLex.injective
  funext i
  have hi := LinearMap.mem_ker.mp (hker (Submodule.mem_top
    (x := toRat (toLex (Pi.single i (1 : ℤ) : Fin (m + 1) → ℤ)))))
  rw [rationalWeight_toRat, exponentHom_of_basis, Int.cast_eq_zero] at hi
  exact hi

private theorem transport_translate {K : Type} [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (ξ : Kˣ) (P : Laurent (Index (m + 1))) (a b : Index (m + 1))
    (h : ∀ t : Kˣ, ∑ v ∈ P.coeff.support,
      (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b = 0) (n : ℕ) :
    let z := Units.mk0 (σ (ξ : K)) ((map_ne_zero_iff σ σ.injective).mpr ξ.ne_zero)
    ∑ v ∈ P.coeff.support, (P.coeff v : ℂ) * (z : ℂ) ^ dotZ v a *
      ((z ^ n : ℂˣ) : ℂ) ^ dotZ v b = 0 := by
  intro z
  have he := congrArg σ (h (ξ ^ n))
  simpa only [z, Units.val_pow_eq_pow_val, Units.val_mk0, map_sum, map_mul, map_intCast,
    map_zpow₀, map_pow, map_zero] using he

/-- After lower-dimensional descent, only the common-component branch
outside all one-parameter translates can survive the finite exclusions. -/
theorem section_outside_translates (hm : 3 ≤ m + 1)
    (ih : ∀ f g : Laurent (Index m), f ≠ 0 → g ≠ 0 → IsRelPrime f g → PairRelations f g)
    {P Q : Laurent (Index (m + 1))} (hPQ : IsRelPrime P Q) :
    ∃ S : Finset (Index (m + 1)), (∀ v ∈ S, v ≠ 0) ∧
    ∀ (K : Type) [Field K] [NumberField K] (ξ : Kˣ) (a : Index (m + 1)),
      ¬ IsOfFinOrder (ξ : K) →
      IntermediateField.adjoin ℚ ({(ξ : K)} : Set K) = ⊤ →
      (∀ d : ℤ, (∀ i : Fin (m + 1), d ∣ ofLex a i) → IsUnit d) →
      Set.InjOn (exponentHom a) P.coeff.support → Set.InjOn (exponentHom a) Q.coeff.support →
      evalMonomialSpecialization a ξ P = 0 → evalMonomialSpecialization a ξ Q = 0 →
      (∀ v ∈ S, exponentHom a v ≠ 0) →
      (¬ ∃ b : Index (m + 1), b ≠ 0 ∧ ∀ t : Kˣ,
        (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 ∧
        (∑ v ∈ Q.coeff.support, (Q.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0) ∧
      ∃ (e₁ e₂ : Index (m + 1)) (α β : ℤ) (d : Polynomial (Polynomial ℚ)),
        a = α • e₁ + β • e₂ ∧ IsCoprime α β ∧ 0 < gramDetZ e₁ e₂ ∧
        d ∣ planePolynomial P e₁ e₂ ∧ d ∣ planePolynomial Q e₁ e₂ ∧
        (d.map (Polynomial.mapRingHom (algebraMap ℚ K))).evalEval
          ((ξ : K) ^ α) ((ξ : K) ^ β) = 0 := by
  classical
  obtain ⟨S, hn, hr⟩ := finite_relations_of_common_translate ih hPQ
  obtain ⟨C, hC⟩ := large_exponent_section_or_translate hm P Q
  obtain ⟨T, ht, hsmall⟩ := finite_perpendicular_relations (q := m + 1) (by omega) ⌈C⌉₊
  refine ⟨S ∪ T, fun v hv => (Finset.mem_union.mp hv).elim (hn v) (ht v), ?_⟩
  intro K _ _ ξ a hnt hgen hprim hPi hQi hP hQ hav
  have hlarge : C < (maxAbs a : ℝ) := by
    by_contra! h
    obtain ⟨v, hv, he⟩ := hsmall a (by exact_mod_cast h.trans (Nat.le_ceil C))
    exact hav v (Finset.mem_union_right _ hv) he
  have hcase := hC K ξ a hnt hgen hprim hPi hQi hP hQ hlarge
  suffices h : ¬ ∃ b : Index (m + 1), b ≠ 0 ∧ ∀ t : Kˣ,
        (∑ v ∈ P.coeff.support, (P.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 ∧
        (∑ v ∈ Q.coeff.support, (Q.coeff v : K) * (ξ : K) ^ dotZ v a * (t : K) ^ dotZ v b) = 0 by
    obtain ⟨e₁, e₂, α, β, d, ha, hc, hg, _, hd⟩ := hcase.resolve_left h
    exact ⟨h, e₁, e₂, α, β, d, ha, hc, hg, hd⟩
  rintro ⟨b, hb, h⟩
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let z := Units.mk0 (σ (ξ : K)) ((map_ne_zero_iff σ σ.injective).mpr ξ.ne_zero)
  have hz : ¬ IsOfFinOrder (z : ℂ) := by
    intro hfin
    obtain ⟨n, hn', he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    apply hnt
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn', σ.injective (by rw [map_pow, map_one]; exact he)⟩
  obtain ⟨v, hv, he⟩ := hr a z hz b hb (fun n =>
    ⟨transport_translate σ ξ P a b (fun t => (h t).1) n,
      transport_translate σ ξ Q a b (fun t => (h t).2) n⟩)
  exact hav v (Finset.mem_union_left _ hv) he

end Manuscript.D26
