module

public import Boyd.LowerBound.MatchedDirections
public import Boyd.Relations.MonomialDirections
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maximal

@[expose] public section

noncomputable section
namespace Manuscript.D26

open Manuscript.D23 FirstLimit UniqueFactorizationMonoid

/-- Prime avoidance extracts two fixed coprime equations from an ideal whose
elements have no common nonunit divisor. -/
theorem coprime_pair_in_ideal {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (I : Ideal R)
    (hI : ∀ d : R, (∀ p ∈ I, d ∣ p) → IsUnit d) :
    ∃ f ∈ I, ∃ g ∈ I, f ≠ 0 ∧ g ≠ 0 ∧ IsRelPrime f g := by
  classical
  let _ : NormalizationMonoid R := Classical.choice inferInstance
  have hex : ∃ f ∈ I, f ≠ 0 := by
    by_contra! h
    exact not_isUnit_zero (hI 0 (fun p hp => zero_dvd_iff.mpr (h p hp)))
  obtain ⟨f, hf, hf0⟩ := hex
  by_cases hunit : IsUnit f
  · exact ⟨f, hf, f, hf, hf0, hf0, fun _ hd _ => isUnit_of_dvd_unit hd hunit⟩
  let S := (normalizedFactors f).toFinset
  let J (p : R) := Ideal.span ({p} : Set R)
  have hp (p : R) (h : p ∈ S) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)
  have hnot : ¬ (I : Set R) ⊆ ⋃ p ∈ (S : Set R), (J p : Set R) := by
    intro h
    obtain ⟨p, hS, hle⟩ := (Ideal.subset_union_prime (I := I) (f := J) (s := S) 0 0
      (fun p h _ _ => (Ideal.span_singleton_prime (hp p h).ne_zero).mpr (hp p h))).mp h
    exact (hp p hS).not_isUnit (hI p (fun x hx => Ideal.mem_span_singleton.mp (hle hx)))
  obtain ⟨g, hg, hgS⟩ := Set.not_subset.mp hnot
  have avoid (p : R) (h : p ∈ normalizedFactors f) : ¬ p ∣ g := fun hd =>
    hgS (Set.mem_iUnion₂.mpr ⟨p, Multiset.mem_toFinset.mpr h, Ideal.mem_span_singleton.mpr hd⟩)
  obtain ⟨p, hpf⟩ := exists_mem_normalizedFactors hf0 hunit
  refine ⟨f, hf, g, hg, hf0, fun he => avoid p hpf (he.symm ▸ dvd_zero p), ?_⟩
  intro d hd hdg
  by_contra hdu
  obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hdu (ne_zero_of_dvd_ne_zero hf0 hd)
  obtain ⟨s, hs, hrs⟩ := exists_mem_normalizedFactors_of_dvd hf0 hr (hrd.trans hd)
  exact avoid s hs (hrs.dvd'.trans (hrd.trans hdg))

variable {m : ℕ}

def tailProjection : Index (m + 1) →+ Index m where
  toFun := tailIdx
  map_zero' := rfl
  map_add' := tailIdx_add

def sliceEquation (E : Index (m + 1) ≃+ Index (m + 1))
    (P : Laurent (Index (m + 1))) (T : Finset (Index (m + 1))) : Laurent (Index m) :=
  ∑ v ∈ T, AddMonoidAlgebra.single (tailIdx (E v)) (P.coeff v)

theorem reconstruct_slice (E : Index (m + 1) ≃+ Index (m + 1))
    (P : Laurent (Index (m + 1))) (T : Finset (Index (m + 1)))
    (k : ℤ) (hk : ∀ v ∈ T, headIdx (E v) = k) :
    AddMonoidAlgebra.single (consIdx k (0 : Index m)) 1 * liftY (sliceEquation E P T) =
      ∑ v ∈ T, AddMonoidAlgebra.single (E v) (P.coeff v) := by
  rw [sliceEquation, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [liftY_single, AddMonoidAlgebra.single_mul_single, one_mul, ← consIdx_add,
    add_zero, zero_add, ← hk v hv, consIdx_head_tail]

private theorem dvd_of_dvd_all_slices (E : Index (m + 1) ≃+ Index (m + 1))
    (P : Laurent (Index (m + 1))) (blocks : Finset (Finset (Index (m + 1))))
    (hc : blocks.biUnion id = P.coeff.support)
    (hd : (blocks : Set (Finset (Index (m + 1)))).PairwiseDisjoint id)
    (hk : ∀ T ∈ blocks, ∃ k : ℤ, ∀ v ∈ T, headIdx (E v) = k)
    {d : Laurent (Index m)} (h : ∀ T ∈ blocks, d ∣ sliceEquation E P T) :
    liftY d ∣ mapLaurent E P := by
  classical
  have heq : mapLaurent E P = ∑ v ∈ P.coeff.support,
      AddMonoidAlgebra.single (E v) (P.coeff v) := by
    conv_lhs => rw [laurent_eq_sum_single P, map_sum]
    exact Finset.sum_congr rfl fun v _ => AddMonoidAlgebra.mapDomain_single
  rw [heq, ← hc, Finset.sum_biUnion hd]
  apply Finset.dvd_sum
  intro T hT
  obtain ⟨k, hTk⟩ := hk T hT
  rw [id_eq, ← reconstruct_slice E P T k hTk]
  exact dvd_mul_of_dvd_right (map_dvd liftY (h T hT)) _

private theorem unit_of_liftY_unit {d : Laurent (Index m)} (hu : IsUnit (liftY d)) :
    IsUnit d := by
  let π := AddMonoidAlgebra.mapDomainRingHom ℤ (tailProjection (m := m))
  have he : π (liftY d) = d := by
    clear hu
    induction d using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | single v c =>
      rw [liftY_single]
      change AddMonoidAlgebra.mapDomain tailProjection (AddMonoidAlgebra.single _ _) = _
      rw [AddMonoidAlgebra.mapDomain_single]
      exact congrArg (fun u => AddMonoidAlgebra.single u c) (tailIdx_consIdx 0 v)
  exact he ▸ hu.map π

/-- A common translate gives a fixed lower-dimensional pair. Any ring
homomorphism annihilating all the slices annihilates that pair. -/
theorem coprime_equations_of_slices (E : Index (m + 1) ≃+ Index (m + 1))
    {P Q : Laurent (Index (m + 1))} (hPQ : IsRelPrime P Q)
    (A B : Finset (Finset (Index (m + 1))))
    (hA : A.biUnion id = P.coeff.support) (hB : B.biUnion id = Q.coeff.support)
    (hdA : (A : Set (Finset (Index (m + 1)))).PairwiseDisjoint id) (hdB : (B : Set (Finset (Index (m + 1)))).PairwiseDisjoint id)
    (hk : ∀ T ∈ A ∪ B, ∃ k : ℤ, ∀ v ∈ T, headIdx (E v) = k) :
    ∃ f g : Laurent (Index m), f ≠ 0 ∧ g ≠ 0 ∧ IsRelPrime f g ∧
      ∀ (K : Type) [Field K] (φ : Laurent (Index m) →+* K),
        (∀ T ∈ A, φ (sliceEquation E P T) = 0) →
        (∀ T ∈ B, φ (sliceEquation E Q T) = 0) → φ f = 0 ∧ φ g = 0 := by
  classical
  let e : (Fin m → ℤ) ≃+ Index m := ⟨toLex, fun _ _ => rfl⟩
  let _ : UniqueFactorizationMonoid (Laurent (Index m)) :=
    (AddMonoidAlgebra.domCongr ℤ ℤ e).toMulEquiv.uniqueFactorizationMonoid
      (FirstLimit.Sparse.laurent_ufd _)
  let S := sliceEquation E P '' (A : Set (Finset (Index (m + 1)))) ∪ sliceEquation E Q '' (B : Set (Finset (Index (m + 1))))
  have hI : ∀ d : Laurent (Index m), (∀ p ∈ Ideal.span S, d ∣ p) → IsUnit d := by
    intro d h
    apply unit_of_liftY_unit
    apply mapLaurent_coprime E hPQ
    · exact dvd_of_dvd_all_slices E P A hA hdA (fun T ht => hk T (Finset.mem_union_left _ ht))
        (fun T ht => h _ (Ideal.subset_span (Or.inl ⟨T, ht, rfl⟩)))
    · exact dvd_of_dvd_all_slices E Q B hB hdB (fun T ht => hk T (Finset.mem_union_right _ ht))
        (fun T ht => h _ (Ideal.subset_span (Or.inr ⟨T, ht, rfl⟩)))
  obtain ⟨f, hf, g, hg, hf0, hg0, hfg⟩ := coprime_pair_in_ideal _ hI
  refine ⟨f, g, hf0, hg0, hfg, fun K _ φ hp hq => ?_⟩
  have hker : Ideal.span S ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ (⟨T, ht, rfl⟩ | ⟨T, ht, rfl⟩)
    · exact hp T ht
    · exact hq T ht
  exact ⟨hker hf, hker hg⟩

end Manuscript.D26
