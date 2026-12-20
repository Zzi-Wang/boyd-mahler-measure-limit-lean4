module

public import Boyd.Specialization.LimitPairs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Nth

@[expose] public section

open Filter Finset Polynomial
open scoped Polynomial

noncomputable section
namespace FirstLimit.Sparse

/-- Coefficient length in the ordinary polynomial coordinates. -/
def polyLength (P : ℤ[X]) : ℝ := ∑ n ∈ P.support, |(P.coeff n : ℝ)|

private theorem readWord_of_length_le (P : ℤ[X]) (N : ℕ) (hP : polyLength P ≤ N) :
    ∃ (c : Fin N → ℤ) (e : Fin N → ℕ),
      (∀ i, c i ∈ Set.Icc (-(N : ℤ)) (N : ℤ)) ∧ readWord c e = P := by
  classical
  have hc : ∀ i, |(P.coeff i : ℝ)| ≤ N := by
    intro i
    by_cases hi : i ∈ P.support
    · exact (Finset.single_le_sum (fun j _ => abs_nonneg (P.coeff j : ℝ)) hi).trans hP
    · rw [Polynomial.notMem_support_iff.mp hi, Int.cast_zero, abs_zero]
      positivity
  have hs : P.support.card ≤ N := by
    have hl : (P.support.card : ℝ) ≤ polyLength P := by
      calc
        (P.support.card : ℝ) = ∑ _ ∈ P.support, (1 : ℝ) := by simp
        _ ≤ polyLength P := Finset.sum_le_sum fun i hi => by
          exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.mp hi)
    exact_mod_cast hl.trans hP
  let enumerate : Fin P.support.card ≃ P.support := P.support.equivFin.symm
  let idx (i : Fin N) : ℕ :=
    if h : i.val < P.support.card then (enumerate ⟨i, h⟩).val else 0
  let coeff (i : Fin N) : ℤ :=
    if i.val < P.support.card then P.coeff (idx i) else 0
  refine ⟨coeff, idx, ?_, ?_⟩
  · intro i
    unfold coeff
    split_ifs with hi
    · exact abs_le.mp (by exact_mod_cast hc (idx i))
    · exact ⟨by omega, by omega⟩
  · unfold readWord
    let j : Fin P.support.card ↪ Fin N := Fin.castLEEmb hs
    have hmap : ∑ i : Fin N, C (coeff i) * X ^ idx i =
        ∑ i ∈ Finset.univ.map j, C (coeff i) * X ^ idx i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hout : ¬ i.val < P.support.card := by
        intro h
        exact hi (Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [coeff, hout]
    rw [hmap, Finset.sum_map]
    have hsum : ∑ i : Fin P.support.card, C (coeff (j i)) * X ^ idx (j i) =
        ∑ i : Fin P.support.card, C (P.coeff (enumerate i)) * X ^ (enumerate i).val := by
      apply Finset.sum_congr rfl
      intro i _
      simp [coeff, idx, j]
    rw [hsum]
    calc
      _ = ∑ i : P.support, C (P.coeff i) * X ^ i.val :=
        Fintype.sum_equiv enumerate _ _ (fun _ => rfl)
      _ = P := (Finset.sum_coe_sort P.support (fun i => C (P.coeff i) * X ^ i)).trans
        P.as_sum_support_C_mul_X_pow.symm

/-- Draft 26, fixed lists and the diagonal subsequence in the finite-list
lemma. The two bounded-length words use one common stabilizing subsequence. -/
theorem bounded_words_subsequence {A B : ℕ → ℤ[X]} (N : ℕ)
    (hA : ∀ k, polyLength (A k) ≤ N) (hB : ∀ k, polyLength (B k) ≤ N) :
    ∃ (φ : ℕ → ℕ) (c : Positions N → ℤ) (e : ℕ → Positions N → ℕ),
      StrictMono φ ∧ stable e ∧ ∀ k,
        output e c true k = A (φ k) ∧ output e c false k = B (φ k) := by
  let P (k : ℕ) (b : Bool) := if b then A k else B k
  have hp (k : ℕ) (b : Bool) : polyLength (P k b) ≤ N := by
    cases b
    · exact hB k
    · exact hA k
  choose c e hc he using fun k b => readWord_of_length_le (P k b) N (hp k b)
  let sequence (k : ℕ) : Positions N → Set.Icc (-(N : ℤ)) (N : ℤ) :=
    fun i => ⟨c k i.1 i.2, hc k i.1 i.2⟩
  obtain ⟨word, hword⟩ := Finite.exists_infinite_fiber sequence
  let pick := Nat.nth (fun k => sequence k = word)
  have hinf : (Set.ofPred (fun k => sequence k = word)).Infinite :=
    Set.infinite_coe_iff.mp hword
  have hmono : StrictMono pick := Nat.nth_strictMono hinf
  have hpick k : sequence (pick k) = word := Nat.nth_mem_of_infinite hinf _
  let exponent (k : ℕ) (i : Positions N) := e (pick k) i.1 i.2
  obtain ⟨subseq, hsubseq, hstable⟩ := stabilize exponent
  refine ⟨pick ∘ subseq, fun i => (word i).val, exponent ∘ subseq, hmono.comp hsubseq, hstable, ?_⟩
  intro k
  suffices hb : ∀ (b : Bool),
      output (exponent ∘ subseq) (fun i => (word i).val) b k = P (pick (subseq k)) b by
    exact ⟨hb true, hb false⟩
  intro b
  unfold output
  rw [← he (pick (subseq k)) b]
  congr 1
  funext i
  exact (congrArg (fun w : Positions N → Set.Icc (-(N : ℤ)) (N : ℤ) =>
    (w (b, i)).val) (hpick (subseq k))).symm

end FirstLimit.Sparse
