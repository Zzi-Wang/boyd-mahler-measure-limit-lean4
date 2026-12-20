module

public import Boyd.LowerBound.RationalEstimates
public import Boyd.LowerBound.Smyth
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

noncomputable section

open scoped BigOperators Manuscript.D23
open MeasureTheory Filter Topology Real Finset UnitAddTorus
open Manuscript.D23 Manuscript.D26

namespace FirstLimit

/-!
# Draft 27, Section 2: Lattice Reduction, Vertex Coefficients, and Lemma `le:geo`

Proves:
1. Basic helpers for `FirstLimit.Sparse.invert`, signed monomials, and units in `Laurent (Index s)`.
2. `reduce_to_full_rank`: reduces any nonzero `P : Laurent (Index s)` coprime to `invert P` with
   `newtonDim P = r` to a full-rank `Q : Laurent (Index r)` preserving coprimality and `logMeasure`.
3. `make_primitive` and `extend_primitive_weight`: any nonzero integral weight scales to a primitive
   weight, which extends to a unimodular coordinate equivalence `e : Index r ≃+ Index r` with
   first coordinate equal to the weight.
4. `vertex_coeff_log_le`: for any exposed vertex `v` of `P`, `Real.log |(P.coeff v : ℝ)| ≤ logMeasure P`,
   hence `P.coeff v = 1 ∨ P.coeff v = -1` whenever `logMeasure P < Real.log 2`.
5. `lemma_geo`: Draft 27 Lemma `le:geo` (either a matched primitive integral weight with `D_w` not
   a scalar multiple of a monomial, or an unmatched primitive integral weight on a separating
   hyperplane `w · n₀ = 0` whose two faces `A, B` have equal minimum weight, `A ≠ B`, and
   `facePoly u A = facePoly u B` for every `u` with `u · n₀ ≠ 0`).
-/

/-! ### Part 1: Basic Laurent and Reciprocal Helpers -/

lemma laurent_coeff_finset_sum {s : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Laurent (Index s)) (v : Index s) :
    (∑ i ∈ S, f i).coeff v = ∑ i ∈ S, (f i).coeff v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a + ∑ i ∈ t, f i).coeff v = _
    rw [show (f a + ∑ i ∈ t, f i).coeff v = (f a).coeff v + (∑ i ∈ t, f i).coeff v from rfl, ih]

lemma laurent_eq_sum_single {s : ℕ} (P : Laurent (Index s)) :
    P = ∑ v ∈ P.coeff.support, AddMonoidAlgebra.single v (P.coeff v) := by
  ext u
  rw [laurent_coeff_finset_sum]
  by_cases hu : u ∈ P.coeff.support
  · rw [Finset.sum_eq_single u]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro v _ hvu
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h => absurd h.symm hvu]
    · intro h; exact absurd hu h
  · rw [Finsupp.notMem_support_iff.mp hu]
    symm
    refine Finset.sum_eq_zero fun v hv => ?_
    have hvu : v ≠ u := fun h => hu (h ▸ hv)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h => absurd h.symm hvu]

theorem invert_coeff {s : ℕ} (P : Laurent (Index s)) (v : Index s) :
    (FirstLimit.Sparse.invert P).coeff v = P.coeff (-v) := by
  conv_lhs => rw [laurent_eq_sum_single P]
  rw [map_sum, laurent_coeff_finset_sum]
  have hsingle : ∀ u : Index s,
      (FirstLimit.Sparse.invert (AddMonoidAlgebra.single u (P.coeff u))).coeff v =
        if v = -u then P.coeff u else 0 := fun u => by
    change (AddMonoidAlgebra.mapDomain (fun w : Index s => -w)
      (AddMonoidAlgebra.single u (P.coeff u))).coeff v = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [hsingle]
  by_cases hv : -v ∈ P.coeff.support
  · rw [Finset.sum_eq_single (-v)]
    · simp
    · intro u _ huv
      exact ite_eq_right_iff.mpr fun h => absurd (by rw [h, neg_neg]) huv
    · intro h; exact absurd hv h
  · rw [Finsupp.notMem_support_iff.mp hv]
    refine Finset.sum_eq_zero fun u hu => ?_
    exact ite_eq_right_iff.mpr fun h => absurd (by rw [h, neg_neg]; exact hu) hv

theorem invert_support {s : ℕ} (P : Laurent (Index s)) :
    (FirstLimit.Sparse.invert P).coeff.support = P.coeff.support.image (fun v => -v) := by
  ext v
  simp only [Finsupp.mem_support_iff, invert_coeff, mem_image]
  constructor
  · intro hv; exact ⟨-v, hv, neg_neg v⟩
  · rintro ⟨u, hu, rfl⟩; simpa using hu

theorem invert_involutive {s : ℕ} (P : Laurent (Index s)) :
    FirstLimit.Sparse.invert (FirstLimit.Sparse.invert P) = P := by
  ext v; rw [invert_coeff, invert_coeff, neg_neg]

theorem invert_single {s : ℕ} (v : Index s) (c : ℤ) :
    FirstLimit.Sparse.invert (AddMonoidAlgebra.single v c) = AddMonoidAlgebra.single (-v) c := by
  change AddMonoidAlgebra.mapDomain (fun w : Index s => -w) (AddMonoidAlgebra.single v c) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem single_mul_coeff {s : ℕ} (u : Index s) (c : ℤ) (P : Laurent (Index s)) (v : Index s) :
    (AddMonoidAlgebra.single u c * P).coeff v = c * P.coeff (v - u) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [mul_add]
    change (AddMonoidAlgebra.single u c * p).coeff v +
      (AddMonoidAlgebra.single u c * q).coeff v = _
    rw [hp, hq]
    change _ = c * (p.coeff (v - u) + q.coeff (v - u)); ring
  | single a b =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : v = u + a ↔ v - u = a :=
      ⟨fun h => by rw [h]; abel, fun h => by rw [← h]; abel⟩
    by_cases h : v = u + a
    · rw [ite_eq_left_iff.mpr fun hc => absurd h hc,
        ite_eq_left_iff.mpr fun hc => absurd (hiff.mp h) hc]
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h,
        ite_eq_right_iff.mpr fun hc => absurd (hiff.mpr hc) h, mul_zero]

theorem single_mul_support {s : ℕ} {c : ℤ} (hc : c ≠ 0) (u : Index s) (P : Laurent (Index s)) :
    (AddMonoidAlgebra.single u c * P).coeff.support = P.coeff.support.image (fun v => u + v) := by
  ext v
  simp only [Finsupp.mem_support_iff, single_mul_coeff, mul_ne_zero_iff, mem_image]
  constructor
  · rintro ⟨_, hv⟩; exact ⟨v - u, hv, by abel⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨hc, by simpa [add_sub_cancel_left] using hw⟩

theorem single_pm_isUnit {s : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (v : Index s) :
    IsUnit (AddMonoidAlgebra.single v ε : Laurent (Index s)) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨AddMonoidAlgebra.single (-v) ε, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel,
    show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num]
  rfl

theorem torusEval_single {s : ℕ} (v : Index s) (c : ℤ) (x : Torus s) :
    torusEval (AddMonoidAlgebra.single v c) x = (c : ℂ) * charF v x := by
  rw [← evalHom_apply, evalHom, AddMonoidAlgebra.lift_single]
  simp

theorem torusEval_single_pm_norm {s : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (v : Index s) (P : Laurent (Index s)) (x : Torus s) :
    ‖torusEval (AddMonoidAlgebra.single v ε * P) x‖ = ‖torusEval P x‖ := by
  rw [eval_mul, norm_mul, torusEval_single, norm_mul, char_norm, mul_one, Complex.norm_intCast]
  have h1 : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [h1, one_mul]

theorem charF_neg {s : ℕ} (v : Index s) (x : Torus s) :
    charF (-v) x = starRingEnd ℂ (charF v x) := by
  have h1 : charF (-v) x * charF v x = 1 := by
    rw [← char_add, neg_add_cancel, char_zero]
  have h2 : starRingEnd ℂ (charF v x) * charF v x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, char_norm]; norm_num
  have hne : charF v x ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem torusEval_invert {s : ℕ} (P : Laurent (Index s)) (x : Torus s) :
    torusEval (FirstLimit.Sparse.invert P) x = starRingEnd ℂ (torusEval P x) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [torusEval]
  | add p q hp hq =>
    have hadd : ∀ (A B : Laurent (Index s)),
        torusEval (A + B) x = torusEval A x + torusEval B x := fun A B => by
      rw [← evalHom_apply, ← evalHom_apply, ← evalHom_apply, map_add]
    rw [map_add, hadd, hadd, hp, hq, map_add]
  | single v c =>
    rw [invert_single, torusEval_single, torusEval_single, map_mul, map_intCast, charF_neg]

theorem torusEval_invert_norm {s : ℕ} (P : Laurent (Index s)) (x : Torus s) :
    ‖torusEval (FirstLimit.Sparse.invert P) x‖ = ‖torusEval P x‖ := by
  rw [torusEval_invert, Complex.norm_conj]

theorem mapLaurent_invert {s : ℕ} (e : Index s ≃+ Index s) (P : Laurent (Index s)) :
    mapLaurent e (FirstLimit.Sparse.invert P) = FirstLimit.Sparse.invert (mapLaurent e P) := by
  ext v
  have h1 : (mapLaurent e (FirstLimit.Sparse.invert P)).coeff v =
      (FirstLimit.Sparse.invert P).coeff (e.symm v) := by
    conv_lhs => rw [← e.apply_symm_apply v]
    exact mapLaurent_coeff e _ _
  have h2 : (FirstLimit.Sparse.invert (mapLaurent e P)).coeff v =
      (mapLaurent e P).coeff (-v) := invert_coeff _ _
  have h3 : (mapLaurent e P).coeff (-v) = P.coeff (e.symm (-v)) := by
    conv_lhs => rw [← e.apply_symm_apply (-v)]
    exact mapLaurent_coeff e _ _
  rw [h1, h2, h3, invert_coeff, map_neg e.symm]

theorem mapLaurent_logMeasure {s : ℕ} (e : Index s ≃+ Index s) (P : Laurent (Index s)) :
    logMeasure (mapLaurent e P) = logMeasure P := by
  unfold logMeasure
  simp_rw [mapLaurent_eval]
  let gH : Torus s ≃ₜ Torus s :=
    { toEquiv := (dualTorusEquiv e).toEquiv
      continuous_toFun := dualTorus_cont e
      continuous_invFun := dualTorus_cont e.symm }
  exact (dualTorusEquiv_mp e).integral_comp gH.measurableEmbedding (fun y => Real.log ‖torusEval P y‖)

theorem shiftPoly_logMeasure {s : ℕ} (m : Index s) (P : Laurent (Index s)) :
    logMeasure (shiftPoly m P) = logMeasure P := by
  unfold logMeasure
  congr 1; funext x; rw [shiftPoly_norm_eval]

theorem single_pm_logMeasure {s : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (v : Index s) (P : Laurent (Index s)) :
    logMeasure (AddMonoidAlgebra.single v ε * P) = logMeasure P := by
  unfold logMeasure
  congr 1; funext x; rw [torusEval_single_pm_norm hε]

theorem invert_logMeasure {s : ℕ} (P : Laurent (Index s)) :
    logMeasure (FirstLimit.Sparse.invert P) = logMeasure P := by
  unfold logMeasure
  congr 1; funext x; rw [torusEval_invert_norm]

/-- Every unit of `Laurent (Index s)` is a signed monomial, hence has `newtonDim = 0`. -/
theorem newtonDim_eq_zero_of_isUnit {s : ℕ} {P : Laurent (Index s)} (hP : IsUnit P) :
    newtonDim P = 0 := by
  -- Use `torusEval`: if `P * Q = 1` then `P` has `supp` of cardinality 1 (standard graded/lex proof).
  obtain ⟨Q, hPQ⟩ := isUnit_iff_exists_inv.mp hP
  have hP0 : P ≠ 0 := fun h => by simp [h] at hPQ
  have hQ0 : Q ≠ 0 := fun h => by simp [h] at hPQ
  have hPs : P.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hP0 (AddMonoidAlgebra.ext h))
  have hQs : Q.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hQ0 (AddMonoidAlgebra.ext h))
  let pmin := P.coeff.support.min' hPs
  let pmax := P.coeff.support.max' hPs
  let qmin := Q.coeff.support.min' hQs
  let qmax := Q.coeff.support.max' hQs
  have hpmin_mem : pmin ∈ P.coeff.support := Finset.min'_mem _ _
  have hpmax_mem : pmax ∈ P.coeff.support := Finset.max'_mem _ _
  have hqmin_mem : qmin ∈ Q.coeff.support := Finset.min'_mem _ _
  have hqmax_mem : qmax ∈ Q.coeff.support := Finset.max'_mem _ _
  have hcoeff_min : (P * Q).coeff (pmin + qmin) = P.coeff pmin * Q.coeff qmin := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single pmin]
    · rw [Finsupp.sum, Finset.sum_eq_single qmin]
      · simp
      · intro b hb hbq
        have hlt : pmin + qmin < pmin + b :=
          add_lt_add_of_le_of_lt le_rfl (lt_of_le_of_ne (Finset.min'_le _ b hb) hbq.symm)
        exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne'
      · intro h; exact absurd hqmin_mem h
    · intro a ha hap
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have h1 : pmin < a := lt_of_le_of_ne (Finset.min'_le _ a ha) hap.symm
      have h2 : qmin ≤ b := Finset.min'_le _ b hb
      have hlt : pmin + qmin < a + b := add_lt_add_of_lt_of_le h1 h2
      exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne'
    · intro h; exact absurd hpmin_mem h
  have hcoeff_max : (P * Q).coeff (pmax + qmax) = P.coeff pmax * Q.coeff qmax := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single pmax]
    · rw [Finsupp.sum, Finset.sum_eq_single qmax]
      · simp
      · intro b hb hbq
        have hlt : pmax + b < pmax + qmax :=
          add_lt_add_of_le_of_lt le_rfl (lt_of_le_of_ne (Finset.le_max' _ b hb) hbq)
        exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne
      · intro h; exact absurd hqmax_mem h
    · intro a ha hap
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have h1 : a < pmax := lt_of_le_of_ne (Finset.le_max' _ a ha) hap
      have h2 : b ≤ qmax := Finset.le_max' _ b hb
      have hlt : a + b < pmax + qmax := add_lt_add_of_lt_of_le h1 h2
      exact ite_eq_right_iff.mpr fun h => absurd h hlt.ne
    · intro h; exact absurd hpmax_mem h
  have h1_supp : ∀ w : Index s, (1 : Laurent (Index s)).coeff w ≠ 0 → w = 0 := by
    intro w hw
    change (AddMonoidAlgebra.single (0 : Index s) (1 : ℤ)).coeff w ≠ 0 at hw
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
    by_contra hne
    exact hw (ite_eq_right_iff.mpr fun h => absurd h hne)
  have hmin0 : pmin + qmin = 0 := by
    apply h1_supp
    rw [← hPQ, hcoeff_min]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hpmin_mem) (Finsupp.mem_support_iff.mp hqmin_mem)
  have hmax0 : pmax + qmax = 0 := by
    apply h1_supp
    rw [← hPQ, hcoeff_max]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hpmax_mem) (Finsupp.mem_support_iff.mp hqmax_mem)
  have hp_le : pmin ≤ pmax := Finset.min'_le _ pmax hpmax_mem
  have hq_le : qmin ≤ qmax := Finset.min'_le _ qmax hqmax_mem
  have hp_eq : pmin = pmax := by
    by_contra hne
    have hlt : pmin + qmin < pmax + qmax :=
      add_lt_add_of_lt_of_le (lt_of_le_of_ne hp_le hne) hq_le
    rw [hmin0, hmax0] at hlt
    exact lt_irrefl _ hlt
  have hdiff_bot : diffSpace P = ⊥ := by
    rw [diffSpace, Submodule.span_eq_bot]
    rintro w ⟨u, hu, v, hv, rfl⟩
    have hu' : u = pmin := le_antisymm (hp_eq ▸ Finset.le_max' _ u hu) (Finset.min'_le _ u hu)
    have hv' : v = pmin := le_antisymm (hp_eq ▸ Finset.le_max' _ v hv) (Finset.min'_le _ v hv)
    rw [hu', hv', sub_self]
  unfold newtonDim
  rw [hdiff_bot, finrank_bot]

/-! ### Part 2: Lattice Reduction to Full Rank `r = newtonDim P` -/

/-- Dual torus isomorphism for an arbitrary additive equivalence `Index s ≃+ Index r × Index k`. -/
private def dualTorusProd {s r k : ℕ} (e : Index s ≃+ Index r × Index k) :
    Torus r × Torus k →+ Torus s where
  toFun p i :=
    (∑ j : Fin r, (ofLex (e (toLex (Pi.single i 1))).1 j) • p.1 j) +
    (∑ j : Fin k, (ofLex (e (toLex (Pi.single i 1))).2 j) • p.2 j)
  map_zero' := by ext i; simp
  map_add' p q := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, sum_add_distrib]
    abel

private def dualTorusProdInv {s r k : ℕ} (e : Index s ≃+ Index r × Index k) :
    Torus s →+ Torus r × Torus k where
  toFun x :=
    (fun i => ∑ j : Fin s, (ofLex (e.symm (toLex (Pi.single i 1), 0)) j) • x j,
     fun i => ∑ j : Fin s, (ofLex (e.symm (0, toLex (Pi.single i 1))) j) • x j)
  map_zero' := by ext i <;> simp
  map_add' x y := by ext i <;> simp [smul_add, sum_add_distrib]

private lemma index_prod_decomp {r k : ℕ} (p : Index r × Index k) :
    p = (∑ i : Fin r, (ofLex p.1 i) • (toLex (Pi.single i (1 : ℤ)), (0 : Index k))) +
        (∑ j : Fin k, (ofLex p.2 j) • ((0 : Index r), toLex (Pi.single j (1 : ℤ)))) := by
  apply Prod.ext
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    have h0 : ∑ j : Fin k, ((ofLex p.2 j) • ((0 : Index r), toLex (Pi.single j (1 : ℤ) : Fin k → ℤ))).1 = 0 := by
      simp
    rw [h0, add_zero]
    conv_lhs => rw [index_basis_sum p.1]
    rfl
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    have h0 : ∑ i : Fin r, ((ofLex p.1 i) • (toLex (Pi.single i (1 : ℤ) : Fin r → ℤ), (0 : Index k))).2 = 0 := by
      simp
    rw [h0, zero_add]
    conv_lhs => rw [index_basis_sum p.2]
    rfl

private lemma ofLex_sum {m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Index m) (j : Fin m) :
    ofLex (∑ a ∈ S, f a) j = ∑ a ∈ S, ofLex (f a) j := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact congrArg (ofLex (f a) j + ·) ih

private lemma dualTorusProd_equiv {s r k : ℕ} (e : Index s ≃+ Index r × Index k) :
    Function.LeftInverse (dualTorusProdInv e) (dualTorusProd e) ∧
    Function.RightInverse (dualTorusProdInv e) (dualTorusProd e) := by
  constructor
  · intro p
    have he1 : ∀ u : Index s,
        (∑ i : Fin s, (ofLex u i) • (e (toLex (Pi.single i 1))).1) = (e u).1 ∧
        (∑ i : Fin s, (ofLex u i) • (e (toLex (Pi.single i 1))).2) = (e u).2 := by
      intro u
      have h := congrArg e (index_basis_sum u)
      rw [map_sum] at h
      simp_rw [map_zsmul] at h
      constructor
      · have h1 := congrArg Prod.fst h; rw [Prod.fst_sum] at h1; exact h1.symm
      · have h2 := congrArg Prod.snd h; rw [Prod.snd_sum] at h2; exact h2.symm
    ext i
    · change ∑ j : Fin s, ofLex (e.symm (toLex (Pi.single i 1), 0)) j •
        ((∑ a : Fin r, ofLex (e (toLex (Pi.single j 1))).1 a • p.1 a) +
         (∑ b : Fin k, ofLex (e (toLex (Pi.single j 1))).2 b • p.2 b)) = p.1 i
      simp_rw [smul_add, sum_add_distrib, smul_sum, ← mul_smul]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      have hc1 : ∀ a : Fin r,
          ∑ j : Fin s, (ofLex (e.symm (toLex (Pi.single i 1), 0)) j *
            ofLex (e (toLex (Pi.single j 1))).1 a) • p.1 a =
          (if a = i then (1 : ℤ) else 0) • p.1 a := fun a => by
        rw [← sum_smul]
        congr 1
        have h := (he1 (e.symm (toLex (Pi.single i 1), 0))).1
        rw [AddEquiv.apply_symm_apply] at h
        have ha := congrArg (fun v : Index r => ofLex v a) h
        rw [ofLex_sum] at ha
        change (∑ j : Fin s, ofLex (e.symm (toLex (Pi.single i 1), 0)) j *
          ofLex (e (toLex (Pi.single j 1))).1 a) = (Pi.single i (1 : ℤ) : Fin r → ℤ) a at ha
        rwa [Pi.single_apply] at ha
      have hc2 : ∀ b : Fin k,
          ∑ j : Fin s, (ofLex (e.symm (toLex (Pi.single i 1), 0)) j *
            ofLex (e (toLex (Pi.single j 1))).2 b) • p.2 b = 0 := fun b => by
        rw [← sum_smul]
        have h := (he1 (e.symm (toLex (Pi.single i 1), 0))).2
        rw [AddEquiv.apply_symm_apply] at h
        have hb := congrArg (fun v : Index k => ofLex v b) h
        rw [ofLex_sum] at hb
        change (∑ j : Fin s, ofLex (e.symm (toLex (Pi.single i 1), 0)) j *
          ofLex (e (toLex (Pi.single j 1))).2 b) = 0 at hb
        rw [hb, zero_smul]
      simp_rw [hc1, hc2, sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai]
      · intro h; exact (h (mem_univ i)).elim
    · change ∑ j : Fin s, ofLex (e.symm (0, toLex (Pi.single i 1))) j •
        ((∑ a : Fin r, ofLex (e (toLex (Pi.single j 1))).1 a • p.1 a) +
         (∑ b : Fin k, ofLex (e (toLex (Pi.single j 1))).2 b • p.2 b)) = p.2 i
      simp_rw [smul_add, sum_add_distrib, smul_sum, ← mul_smul]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      have hc1 : ∀ a : Fin r,
          ∑ j : Fin s, (ofLex (e.symm (0, toLex (Pi.single i 1))) j *
            ofLex (e (toLex (Pi.single j 1))).1 a) • p.1 a = 0 := fun a => by
        rw [← sum_smul]
        have h := (he1 (e.symm (0, toLex (Pi.single i 1)))).1
        rw [AddEquiv.apply_symm_apply] at h
        have ha := congrArg (fun v : Index r => ofLex v a) h
        rw [ofLex_sum] at ha
        change (∑ j : Fin s, ofLex (e.symm (0, toLex (Pi.single i 1))) j *
          ofLex (e (toLex (Pi.single j 1))).1 a) = 0 at ha
        rw [ha, zero_smul]
      have hc2 : ∀ b : Fin k,
          ∑ j : Fin s, (ofLex (e.symm (0, toLex (Pi.single i 1))) j *
            ofLex (e (toLex (Pi.single j 1))).2 b) • p.2 b =
          (if b = i then (1 : ℤ) else 0) • p.2 b := fun b => by
        rw [← sum_smul]
        congr 1
        have h := (he1 (e.symm (0, toLex (Pi.single i 1)))).2
        rw [AddEquiv.apply_symm_apply] at h
        have hb := congrArg (fun v : Index k => ofLex v b) h
        rw [ofLex_sum] at hb
        change (∑ j : Fin s, ofLex (e.symm (0, toLex (Pi.single i 1))) j *
          ofLex (e (toLex (Pi.single j 1))).2 b) = (Pi.single i (1 : ℤ) : Fin k → ℤ) b at hb
        rwa [Pi.single_apply] at hb
      simp_rw [hc1, hc2, sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro h; exact (h (mem_univ i)).elim
  · intro x
    ext i
    change (∑ a : Fin r, ofLex (e (toLex (Pi.single i 1))).1 a •
        ∑ j : Fin s, ofLex (e.symm (toLex (Pi.single a 1), 0)) j • x j) +
      (∑ b : Fin k, ofLex (e (toLex (Pi.single i 1))).2 b •
        ∑ j : Fin s, ofLex (e.symm (0, toLex (Pi.single b 1))) j • x j) = x i
    simp_rw [smul_sum, ← mul_smul]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← sum_add_distrib]
    have hcoeff : ∀ j : Fin s,
        (∑ a : Fin r, (ofLex (e (toLex (Pi.single i 1))).1 a *
            ofLex (e.symm (toLex (Pi.single a 1), 0)) j) • x j) +
        (∑ b : Fin k, (ofLex (e (toLex (Pi.single i 1))).2 b *
            ofLex (e.symm (0, toLex (Pi.single b 1))) j) • x j) =
        (if j = i then (1 : ℤ) else 0) • x j := fun j => by
      rw [← sum_smul, ← sum_smul, ← add_smul]
      congr 1
      have h := congrArg e.symm (index_prod_decomp (e (toLex (Pi.single i 1))))
      rw [AddEquiv.symm_apply_apply, map_add, map_sum, map_sum] at h
      simp_rw [map_zsmul] at h
      have hj := congrArg (fun v : Index s => ofLex v j) h
      change ofLex (toLex (Pi.single i (1 : ℤ) : Fin s → ℤ)) j =
        ofLex (∑ a : Fin r, ofLex (e (toLex (Pi.single i 1))).1 a •
          e.symm (toLex (Pi.single a 1), 0)) j +
        ofLex (∑ b : Fin k, ofLex (e (toLex (Pi.single i 1))).2 b •
          e.symm (0, toLex (Pi.single b 1))) j at hj
      rw [ofLex_sum, ofLex_sum] at hj
      change (Pi.single i (1 : ℤ) : Fin s → ℤ) j =
        (∑ a : Fin r, ofLex (e (toLex (Pi.single i 1))).1 a *
          ofLex (e.symm (toLex (Pi.single a 1), 0)) j) +
        (∑ b : Fin k, ofLex (e (toLex (Pi.single i 1))).2 b *
          ofLex (e.symm (0, toLex (Pi.single b 1))) j) at hj
      rw [Pi.single_apply] at hj
      exact hj.symm
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact (h (mem_univ i)).elim

private lemma dualTorusProd_mp {s r k : ℕ} (e : Index s ≃+ Index r × Index k) :
    MeasurePreserving (dualTorusProd e) (volume : Measure (Torus r × Torus k)) volume := by
  let g : Torus r × Torus k ≃+ Torus s :=
    { toFun := dualTorusProd e
      invFun := dualTorusProdInv e
      left_inv := (dualTorusProd_equiv e).1
      right_inv := (dualTorusProd_equiv e).2
      map_add' := (dualTorusProd e).map_add' }
  have hcont : Continuous g := by
    apply continuous_pi; intro i
    change Continuous (fun p : Torus r × Torus k =>
      (∑ j : Fin r, (ofLex (e (toLex (Pi.single i 1))).1 j) • p.1 j) +
      (∑ j : Fin k, (ofLex (e (toLex (Pi.single i 1))).2 j) • p.2 j))
    fun_prop
  have hmeas : Measurable g := hcont.measurable
  refine ⟨hmeas, ?_⟩
  let μ' : Measure (Torus s) := Measure.map g volume
  have hprob : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hinv : Measure.IsAddLeftInvariant μ' := by
    constructor
    intro a
    change Measure.map (a + ·) (Measure.map g volume) = Measure.map g volume
    rw [Measure.map_map (continuous_const_add a).measurable hmeas]
    have hcomp : ((a + ·) ∘ g) = (g ∘ (g.symm a + ·)) := by
      funext p; simp [Function.comp_apply, map_add]
    have hmp_prod : MeasurePreserving (g.symm a + ·) (volume : Measure (Torus r × Torus k)) volume := by
      have h1 := (measurePreserving_add_left (volume : Measure (Torus r)) (g.symm a).1).prod
        (measurePreserving_add_left (volume : Measure (Torus k)) (g.symm a).2)
      convert h1 using 1
      funext ⟨x₁, x₂⟩; rfl
    rw [hcomp, ← Measure.map_map hmeas hmp_prod.measurable, hmp_prod.map_eq]
  have heq : μ' = Measure.addHaarScalarFactor μ' volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  have hc1 : Measure.addHaarScalarFactor μ' volume = 1 := by
    have h1 : μ' Set.univ = 1 := measure_univ
    rw [heq, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_eq_one.mp h1
  change μ' = volume
  rw [heq, hc1, one_smul]

private lemma charF_dualTorusProd {s r k : ℕ} (e : Index s ≃+ Index r × Index k)
    (u : Index s) (p : Torus r × Torus k) :
    charF u (dualTorusProd e p) = charF (e u).1 p.1 * charF (e u).2 p.2 := by
  have hchar : ∀ {m : ℕ} (a : ℤ) (v : Index m) (y : Torus m),
      charF (a • v) y = (charF v y) ^ a := by
    intro m a v y
    simp only [charF, mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply]
    rw [← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro j _
    change (((a * ofLex v j) • y j : UnitAddCircle).toCircle : ℂ) = _
    rw [← Circle.coe_zpow, ← AddCircle.toCircle_zsmul, mul_smul, smul_comm]
  have hsum : ∀ {m : ℕ} (S : Finset (Fin s)) (f : Fin s → Index m) (y : Torus m),
      charF (∑ i ∈ S, f i) y = ∏ i ∈ S, charF (f i) y := by
    intro m S f y
    induction S using Finset.cons_induction with
    | empty => simp [char_zero]
    | cons a t ha ih => rw [sum_cons, char_add, prod_cons, ih]
  have htoCircleSum : ∀ {m : ℕ} (S : Finset (Fin m)) (f : Fin m → UnitAddCircle),
      ((∑ j ∈ S, f j).toCircle : ℂ) = ∏ j ∈ S, ((f j).toCircle : ℂ) := by
    intro m S f
    induction S using Finset.cons_induction with
    | empty => simp [AddCircle.toCircle_zero]
    | cons a t ha ih =>
      rw [sum_cons, prod_cons, AddCircle.toCircle_add, Circle.coe_mul, ih]
  have hbasis : ∀ i : Fin s,
      charF (toLex (Pi.single i 1)) (dualTorusProd e p) =
        charF (e (toLex (Pi.single i 1))).1 p.1 * charF (e (toLex (Pi.single i 1))).2 p.2 := by
    intro i
    simp only [charF, mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply]
    rw [Finset.prod_eq_single i]
    · simp only [ofLex_toLex, Pi.single_eq_same, one_zsmul]
      change (((∑ j : Fin r, ofLex (e (toLex (Pi.single i 1))).1 j • p.1 j) +
        (∑ j : Fin k, ofLex (e (toLex (Pi.single i 1))).2 j • p.2 j)).toCircle : ℂ) = _
      rw [AddCircle.toCircle_add, Circle.coe_mul, htoCircleSum, htoCircleSum]
    · intro j _ hj
      simp only [ofLex_toLex, Pi.single_eq_of_ne hj, zero_zsmul, AddCircle.toCircle_zero,
        Circle.coe_one]
    · intro hi; exact (hi (mem_univ i)).elim
  have he_sum : e u = ∑ i : Fin s, (ofLex u i) • e (toLex (Pi.single i 1)) := by
    conv_lhs => rw [index_basis_sum u, map_sum]
    simp_rw [map_zsmul]
  have he1 : (e u).1 = ∑ i : Fin s, (ofLex u i) • (e (toLex (Pi.single i 1))).1 := by
    have := congrArg Prod.fst he_sum; rwa [Prod.fst_sum] at this
  have he2 : (e u).2 = ∑ i : Fin s, (ofLex u i) • (e (toLex (Pi.single i 1))).2 := by
    have := congrArg Prod.snd he_sum; rwa [Prod.snd_sum] at this
  conv_lhs => rw [index_basis_sum u, hsum]
  rw [he1, he2, hsum, hsum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [hchar, hchar, hchar, hbasis, mul_zpow]

/-- Reduction to full-rank Newton dimension: for any nonzero `P : Laurent (Index s)` coprime to
`invert P` with `r = newtonDim P`, there exists `Q : Laurent (Index r)` with `Q ≠ 0`,
`IsRelPrime Q (invert Q)`, `newtonDim Q = r`, and `logMeasure Q = logMeasure P`. -/
theorem reduce_to_full_rank {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P)) :
    ∃ Q : Laurent (Index (newtonDim P)),
      Q ≠ 0 ∧ IsRelPrime Q (FirstLimit.Sparse.invert Q) ∧
      newtonDim Q = newtonDim P ∧ logMeasure Q = logMeasure P := by
  classical
  have hPs : P.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hP (AddMonoidAlgebra.ext h))
  obtain ⟨v₀, hv₀⟩ := hPs
  let P' := Manuscript.D26.shiftPoly (-v₀) P
  have hP'_ne : P' ≠ 0 := shiftPoly_ne_zero hP (-v₀)
  have hP'_dim : newtonDim P' = newtonDim P := by
    unfold newtonDim; rw [shiftPoly_diffSpace]
  have hP'_log : logMeasure P' = logMeasure P := shiftPoly_logMeasure (-v₀) P
  have hP'_cop : IsRelPrime P' (FirstLimit.Sparse.invert P') := by
    have hinv : FirstLimit.Sparse.invert P' = Manuscript.D26.shiftPoly v₀ (FirstLimit.Sparse.invert P) := by
      unfold P' Manuscript.D26.shiftPoly
      rw [map_mul, invert_single, neg_neg]
    rw [hinv]
    exact shiftPoly_coprime hcop (-v₀) v₀
  have h0_mem : (0 : Index s) ∈ P'.coeff.support := by
    rw [shiftPoly_support, mem_image]
    exact ⟨v₀, hv₀, neg_add_cancel v₀⟩
  -- Saturated sublattice `Λ ⊆ (Fin s → ℤ)` corresponding to `diffSpace P'`.
  let toQ : (Fin s → ℤ) →ₗ[ℤ] (Fin s → ℚ) :=
    { toFun := fun u i => (u i : ℚ)
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }
  let Λ : Submodule ℤ (Fin s → ℤ) :=
    { carrier := { u | toQ u ∈ diffSpace P' }
      zero_mem' := by simp [map_zero]
      add_mem' := fun {a b} ha hb => show toQ (a + b) ∈ diffSpace P' by
        rw [map_add]; exact Submodule.add_mem _ ha hb
      smul_mem' := fun c u hu => show toQ (c • u) ∈ diffSpace P' by
        rw [map_smul]
        have : (c : ℤ) • toQ u = (c : ℚ) • toQ u := by ext i; simp
        rw [this]
        exact Submodule.smul_mem _ _ hu }
  -- Every support point of `P'` lies in `Λ`.
  have hsupp_in_Λ : ∀ u ∈ P'.coeff.support, ofLex u ∈ Λ := fun u hu => by
    change toQ (ofLex u) ∈ diffSpace P'
    have hdiff : toRat u - toRat (0 : Index s) ∈ diffSpace P' :=
      Submodule.subset_span ⟨u, hu, 0, h0_mem, rfl⟩
    have h0 : toRat (0 : Index s) = 0 := by ext i; change ((0 : ℤ) : ℚ) = 0; simp
    rw [h0, sub_zero] at hdiff
    exact hdiff
  -- `(Fin s → ℤ) ⧸ Λ` is torsion-free, hence free, hence projective, so `Λ` is a direct summand.
  have htf_quot : Module.IsTorsionFree ℤ ((Fin s → ℤ) ⧸ Λ) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Λ q
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      rw [Submodule.Quotient.mk_eq_zero]
      change toQ (c • u) ∈ diffSpace P' at hcq
      rw [map_smul] at hcq
      have h1 : (c : ℚ) • toQ u ∈ diffSpace P' := by
        have heq : (c : ℚ) • toQ u = (c : ℤ) • toQ u := by ext i; simp
        rwa [heq]
      have h2 := Submodule.smul_mem (diffSpace P') (c : ℚ)⁻¹ h1
      rw [inv_smul_smul₀ (Int.cast_ne_zero.mpr hc)] at h2
      exact h2
  have : Module.Free ℤ ((Fin s → ℤ) ⧸ Λ) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ ((Fin s → ℤ) ⧸ Λ) := Module.Projective.of_free
  have : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  -- Obtain a section of `Λ.mkQ`.
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property Λ.mkQ LinearMap.id Λ.mkQ_surjective
  have hsec_apply : ∀ q, Λ.mkQ (sec q) = q := fun q => LinearMap.congr_fun hsec q
  -- `Fin s → ℤ ≃ₗ[ℤ] Λ × ((Fin s → ℤ) ⧸ Λ)`.
  let splitEquiv : (Fin s → ℤ) ≃ₗ[ℤ] Λ × ((Fin s → ℤ) ⧸ Λ) :=
    { toFun := fun u =>
        (⟨u - sec (Λ.mkQ u), by
          rw [← Submodule.Quotient.mk_eq_zero, show Submodule.Quotient.mk (u - sec (Λ.mkQ u)) =
            Λ.mkQ (u - sec (Λ.mkQ u)) from rfl, map_sub, hsec_apply, sub_self]⟩,
         Λ.mkQ u)
      invFun := fun p => p.1.1 + sec p.2
      left_inv := fun u => by simp
      right_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          have h1 : Λ.mkQ (p.1.1 + sec p.2) = p.2 := by
            rw [map_add, hsec_apply, show Λ.mkQ p.1.1 = 0 from
              (Submodule.Quotient.mk_eq_zero Λ).mpr p.1.2, zero_add]
          rw [h1]; simp
        · dsimp only
          rw [map_add, hsec_apply, show Λ.mkQ p.1.1 = 0 from
            (Submodule.Quotient.mk_eq_zero Λ).mpr p.1.2, zero_add]
      map_add' := fun u v => by
        apply Prod.ext
        · apply Subtype.ext
          change u + v - sec (Λ.mkQ (u + v)) = (u - sec (Λ.mkQ u)) + (v - sec (Λ.mkQ v))
          rw [map_add, map_add]; abel
        · exact map_add Λ.mkQ u v
      map_smul' := fun c u => by
        apply Prod.ext
        · apply Subtype.ext
          change c • u - sec (Λ.mkQ (c • u)) = c • (u - sec (Λ.mkQ u))
          rw [map_smul, map_smul, smul_sub]
        · exact map_smul Λ.mkQ c u }
  -- Compute `Module.finrank ℤ Λ = newtonDim P`.
  let bΛ := Module.finBasis ℤ Λ
  let r' := Module.finrank ℤ Λ
  let bQ := Module.finBasis ℤ ((Fin s → ℤ) ⧸ Λ)
  let k := Module.finrank ℤ ((Fin s → ℤ) ⧸ Λ)
  have hr'_eq : r' = newtonDim P := by
    rw [← hP'_dim]
    unfold newtonDim
    -- Show `toQ ∘ Subtype.val ∘ bΛ` is a `ℚ`-basis of `diffSpace P'`.
    let emb : Fin r' → diffSpace P' := fun i => ⟨toQ (bΛ i).1, (bΛ i).2⟩
    have hli : LinearIndependent ℚ emb := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      -- Clear denominators of `g : Fin r' → ℚ`.
      let D : ℕ := ∏ j : Fin r', (g j).den
      have hD_pos : (0 : ℚ) < (D : ℚ) := by
        exact_mod_cast Finset.prod_pos fun j _ => (g j).pos
      let gZ : Fin r' → ℤ := fun j => (g j).num * ((D / (g j).den : ℕ) : ℤ)
      have hgZ : ∀ j, (gZ j : ℚ) = (D : ℚ) * g j := fun j => by
        dsimp only [gZ]
        have hdvd : (g j).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ j)
        have hmul : ((D / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat : g j = ((g j).num : ℚ) / ((g j).den : ℚ) := (Rat.num_div_den (g j)).symm
        have hden_ne : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g j).pos.ne'
        push_cast
        conv_rhs => rw [hrat]
        field_simp [hden_ne]
        calc ((g j).num : ℚ) * ((D / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ)
            = ((g j).num : ℚ) * (((D / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ)) := by ring
          _ = ((g j).num : ℚ) * (D : ℚ) := by rw [hmul]
      have hsum0 : ∑ j : Fin r', gZ j • bΛ j = 0 := by
        apply Subtype.ext
        ext idx
        have hval := congrArg (fun v : diffSpace P' => v.1 idx) hg
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
        have hscaled : (D : ℚ) * (∑ j : Fin r', g j * ((bΛ j).1 idx : ℚ)) = 0 := by
          rw [show (∑ j : Fin r', g j * ((bΛ j).1 idx : ℚ)) =
              ∑ x : Fin r', g x * (emb x).1 idx from rfl, hval, mul_zero]
        rw [Finset.mul_sum] at hscaled
        have hq : ((∑ j : Fin r', gZ j * (bΛ j).1 idx : ℤ) : ℚ) = 0 := by
          push_cast
          convert hscaled using 2 with j
          rw [hgZ j]; ring
        have hz : ∑ j : Fin r', gZ j * (bΛ j).1 idx = 0 := Int.cast_eq_zero.mp hq
        simpa [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply] using hz
      have hgi0 : gZ i = 0 := by
        have := Fintype.linearIndependent_iff.mp bΛ.linearIndependent gZ hsum0 i
        exact this
      have hq0 : (D : ℚ) * g i = 0 := by rw [← hgZ i, hgi0, Int.cast_zero]
      exact (mul_eq_zero.mp hq0).resolve_left hD_pos.ne'
    have hsp : Submodule.span ℚ (Set.range emb) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨v, hv⟩ _
      -- Any `v ∈ diffSpace P'` is a `ℚ`-linear combination of `toRat u - toRat w` for `u, w ∈ supp P'`.
      have hmem_span : ∀ (x : Fin s → ℚ) (hx : x ∈ diffSpace P'),
          (⟨x, hx⟩ : diffSpace P') ∈ Submodule.span ℚ (Set.range emb) := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨u, hu, w, hw, rfl⟩
          have hsub : ofLex (u - w) ∈ Λ := Λ.sub_mem (hsupp_in_Λ u hu) (hsupp_in_Λ w hw)
          let z : Λ := ⟨ofLex (u - w), hsub⟩
          have hz : z = ∑ j : Fin r', (bΛ.repr z j) • bΛ j := (bΛ.sum_repr z).symm
          have heq : (⟨toRat u - toRat w, Submodule.subset_span ⟨u, hu, w, hw, rfl⟩⟩ : diffSpace P') =
              ∑ j : Fin r', ((bΛ.repr z j : ℤ) : ℚ) • emb j := by
            apply Subtype.ext
            ext idx
            have hidx := congrArg (fun a : Λ => (a.1 idx : ℚ)) hz
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Int.cast_sum, Int.cast_mul] at hidx ⊢
            change (ofLex u idx : ℚ) - (ofLex w idx : ℚ) = _
            have hdiff : (ofLex u idx : ℚ) - (ofLex w idx : ℚ) = (z.1 idx : ℚ) := by
              change _ = ((ofLex u idx - ofLex w idx : ℤ) : ℚ); push_cast; rfl
            rw [hdiff, hidx]
            rfl
          rw [heq]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · exact Submodule.zero_mem _
        · intro a b ha hb hma hmb
          exact Submodule.add_mem _ hma hmb
        · intro c a ha hma
          exact Submodule.smul_mem _ c hma
      exact hmem_span v hv
    let B : Module.Basis (Fin r') ℚ (diffSpace P') := Module.Basis.mk hli hsp.ge
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  -- Build the additive equivalence `e : Index s ≃+ Index (newtonDim P) × Index k`.
  let finEq : Fin r' ≃ Fin (newtonDim P) := Fin.castOrderIso hr'_eq |>.toEquiv
  let bΛ_equiv : Λ ≃ₗ[ℤ] (Fin (newtonDim P) → ℤ) :=
    bΛ.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ finEq.symm)
  let lexEquiv (m : ℕ) : Index m ≃+ (Fin m → ℤ) :=
    { toFun := ofLex
      invFun := toLex
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e : Index s ≃+ Index (newtonDim P) × Index k :=
    (lexEquiv s).trans <|
    splitEquiv.toAddEquiv.trans <|
    (bΛ_equiv.toAddEquiv.prodCongr bQ.equivFun.toAddEquiv).trans <|
    ((lexEquiv (newtonDim P)).symm.prodCongr (lexEquiv k).symm)
  -- For every `u ∈ P'.coeff.support`, `(e u).2 = 0`.
  have he2_zero : ∀ u ∈ P'.coeff.support, (e u).2 = 0 := fun u hu => by
    have hmem : ofLex u ∈ Λ := hsupp_in_Λ u hu
    have hq0 : Λ.mkQ (ofLex u) = 0 := (Submodule.Quotient.mk_eq_zero Λ).mpr hmem
    change toLex (bQ.equivFun (Λ.mkQ (ofLex u))) = 0
    rw [hq0, map_zero]; rfl
  -- Define projection `π₁ : Index s →+ Index (newtonDim P)` and inclusion `ι₁ : Index (newtonDim P) →+ Index s`.
  let π₁ : Index s →+ Index (newtonDim P) := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
  let ι₁ : Index (newtonDim P) →+ Index s := e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  have hπι : π₁.comp ι₁ = AddMonoidHom.id _ := by
    ext v; simp [π₁, ι₁]
  let Q : Laurent (Index (newtonDim P)) := AddMonoidAlgebra.mapDomainRingHom ℤ π₁ P'
  -- Key relation: `mapDomainRingHom ℤ ι₁ Q = P'`.
  have hιQ : AddMonoidAlgebra.mapDomainRingHom ℤ ι₁ Q = P' := by
    have hcomp := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) ι₁ π₁
    change (AddMonoidAlgebra.mapDomainRingHom ℤ ι₁).comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ π₁) P' = P'
    rw [← hcomp]
    conv_lhs => rw [laurent_eq_sum_single P']
    conv_rhs => rw [laurent_eq_sum_single P']
    rw [map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    change AddMonoidAlgebra.mapDomain (ι₁.comp π₁) (AddMonoidAlgebra.single u (P'.coeff u)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    have hfix : ι₁ (π₁ u) = u := by
      change e.symm ((e u).1, 0) = u
      rw [← he2_zero u hu, Prod.mk.eta, AddEquiv.symm_apply_apply]
    rw [AddMonoidHom.comp_apply, hfix]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · -- `Q ≠ 0`
    intro hQ0; rw [hQ0, map_zero] at hιQ; exact hP'_ne hιQ.symm
  · -- `IsRelPrime Q (invert Q)`
    intro d hdQ hdinv
    have hι_inv : AddMonoidAlgebra.mapDomainRingHom ℤ ι₁ (FirstLimit.Sparse.invert Q) =
        FirstLimit.Sparse.invert P' := by
      rw [← hιQ]
      have hc1 := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) ι₁ (-AddMonoidHom.id _)
      have hc2 := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) (-AddMonoidHom.id _) ι₁
      have heq : ι₁.comp (-AddMonoidHom.id _) = (-AddMonoidHom.id _).comp ι₁ := by ext x; simp
      rw [heq] at hc1
      exact DFunLike.congr_fun (hc1.symm.trans hc2) Q
    have hd1 : AddMonoidAlgebra.mapDomainRingHom ℤ ι₁ d ∣ P' := by
      rw [← hιQ]; exact map_dvd _ hdQ
    have hd2 : AddMonoidAlgebra.mapDomainRingHom ℤ ι₁ d ∣ FirstLimit.Sparse.invert P' := by
      rw [← hι_inv]; exact map_dvd _ hdinv
    have hu : IsUnit (AddMonoidAlgebra.mapDomainRingHom ℤ ι₁ d) := hP'_cop hd1 hd2
    have hπu := hu.map (AddMonoidAlgebra.mapDomainRingHom ℤ π₁)
    have hπ_comp := AddMonoidAlgebra.mapDomainRingHom_comp (R := ℤ) π₁ ι₁
    rw [hπι] at hπ_comp
    have hπd : AddMonoidAlgebra.mapDomainRingHom ℤ π₁ (AddMonoidAlgebra.mapDomainRingHom ℤ ι₁ d) = d :=
      by simpa using (DFunLike.congr_fun hπ_comp d).symm
    rwa [hπd] at hπu
  · -- `newtonDim Q = newtonDim P`
    apply le_antisymm
    · exact (Submodule.finrank_le (diffSpace Q)).trans (by simp)
    · -- Show every standard basis vector of `Fin (newtonDim P) → ℚ` lies in `diffSpace Q`
      let ιQ : (Fin (newtonDim P) → ℚ) →ₗ[ℚ] (Fin s → ℚ) :=
        { toFun := fun v j => ∑ i : Fin (newtonDim P), v i * (ofLex (ι₁ (toLex (Pi.single i 1))) j : ℚ)
          map_add' := fun u v => by ext j; simp [add_mul, sum_add_distrib]
          map_smul' := fun c v => by ext j; simp [mul_assoc, mul_sum] }
      have hιQ_toRat : ∀ v : Index (newtonDim P), ιQ (toRat v) = toRat (ι₁ v) := fun v => by
        ext j
        simp only [ιQ, LinearMap.coe_mk, AddHom.coe_mk, toRat]
        have h1 : ofLex (ι₁ v) j = ∑ i : Fin (newtonDim P),
            ofLex v i * ofLex (ι₁ (toLex (Pi.single i 1))) j := by
          conv_lhs => rw [index_basis_sum v, map_sum, ofLex_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul]; rfl
        rw [h1]; push_cast; rfl
      have hQ_coeff : ∀ u ∈ P'.coeff.support, Q.coeff (π₁ u) = P'.coeff u := fun u hu => by
        conv_lhs => rw [show Q = AddMonoidAlgebra.mapDomainRingHom ℤ π₁ P' from rfl,
          laurent_eq_sum_single P']
        rw [map_sum, laurent_coeff_finset_sum]
        rw [Finset.sum_eq_single u]
        · change (AddMonoidAlgebra.mapDomain π₁ (AddMonoidAlgebra.single u (P'.coeff u))).coeff (π₁ u) = _
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_left rfl]
        · intro a ha hau
          change (AddMonoidAlgebra.mapDomain π₁ (AddMonoidAlgebra.single a (P'.coeff a))).coeff (π₁ u) = 0
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          refine ite_eq_right_iff.mpr fun h => absurd ?_ hau
          have ha' : e a = ((e a).1, 0) := Prod.ext rfl (he2_zero a ha)
          have hu' : e u = ((e u).1, 0) := Prod.ext rfl (he2_zero u hu)
          exact e.injective (by rw [ha', hu']; exact Prod.ext h.symm rfl)
        · intro h; exact absurd hu h
      have hmap_sub : diffSpace P' ≤ (diffSpace Q).map ιQ := by
        rw [diffSpace, Submodule.span_le]
        rintro _ ⟨u, hu, w, hw, rfl⟩
        have hπu : π₁ u ∈ Q.coeff.support := by
          rw [Finsupp.mem_support_iff, hQ_coeff u hu]
          exact Finsupp.mem_support_iff.mp hu
        have hπw : π₁ w ∈ Q.coeff.support := by
          rw [Finsupp.mem_support_iff, hQ_coeff w hw]
          exact Finsupp.mem_support_iff.mp hw
        refine ⟨toRat (π₁ u) - toRat (π₁ w), Submodule.subset_span ⟨π₁ u, hπu, π₁ w, hπw, rfl⟩, ?_⟩
        rw [map_sub, hιQ_toRat, hιQ_toRat]
        have hfu : ι₁ (π₁ u) = u := by
          change e.symm ((e u).1, 0) = u
          rw [← he2_zero u hu, Prod.mk.eta, AddEquiv.symm_apply_apply]
        have hfw : ι₁ (π₁ w) = w := by
          change e.symm ((e w).1, 0) = w
          rw [← he2_zero w hw, Prod.mk.eta, AddEquiv.symm_apply_apply]
        rw [hfu, hfw]
      calc newtonDim P = newtonDim P' := hP'_dim.symm
        _ ≤ newtonDim Q := (Submodule.finrank_mono hmap_sub).trans (Submodule.finrank_map_le ιQ (diffSpace Q))
  · -- `logMeasure Q = logMeasure P`
    rw [← hP'_log]
    have heval : ∀ p : Torus (newtonDim P) × Torus k,
        torusEval P' (dualTorusProd e p) = torusEval Q p.1 := fun p => by
      conv_lhs => rw [laurent_eq_sum_single P']
      have hQsum : Q = ∑ u ∈ P'.coeff.support, AddMonoidAlgebra.single (π₁ u) (P'.coeff u) := by
        conv_lhs => rw [show Q = AddMonoidAlgebra.mapDomainRingHom ℤ π₁ P' from rfl,
          laurent_eq_sum_single P', map_sum]
        refine Finset.sum_congr rfl fun u _ => AddMonoidAlgebra.mapDomain_single
      rw [hQsum]
      have hte_sum : ∀ {m : ℕ} (S : Finset (Index s)) (f : Index s → Laurent (Index m)) (y : Torus m),
          torusEval (∑ a ∈ S, f a) y = ∑ a ∈ S, torusEval (f a) y := by
        intro m S f y
        rw [← evalHom_apply, map_sum]
        simp_rw [evalHom_apply]
      rw [hte_sum, hte_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [torusEval_single, torusEval_single, charF_dualTorusProd, he2_zero u hu, char_zero, mul_one]
      rfl
    unfold logMeasure
    let gH : Torus (newtonDim P) × Torus k ≃ₜ Torus s :=
      { toFun := dualTorusProd e
        invFun := dualTorusProdInv e
        left_inv := (dualTorusProd_equiv e).1
        right_inv := (dualTorusProd_equiv e).2
        continuous_toFun := by
          apply continuous_pi; intro i
          change Continuous (fun p : Torus (newtonDim P) × Torus k =>
            (∑ j : Fin (newtonDim P), (ofLex (e (toLex (Pi.single i 1))).1 j) • p.1 j) +
            (∑ j : Fin k, (ofLex (e (toLex (Pi.single i 1))).2 j) • p.2 j))
          fun_prop
        continuous_invFun := by
          refine Continuous.prodMk ?_ ?_
          · apply continuous_pi; intro i
            change Continuous (fun x : Torus s =>
              ∑ j : Fin s, (ofLex (e.symm (toLex (Pi.single i 1), 0)) j) • x j)
            fun_prop
          · apply continuous_pi; intro i
            change Continuous (fun x : Torus s =>
              ∑ j : Fin s, (ofLex (e.symm (0, toLex (Pi.single i 1))) j) • x j)
            fun_prop }
    have hcomp := (dualTorusProd_mp e).integral_comp gH.measurableEmbedding
      (fun x => Real.log ‖torusEval P' x‖)
    rw [← hcomp]
    symm
    change (∫ p : Torus (newtonDim P) × Torus k, Real.log ‖torusEval P' (dualTorusProd e p)‖) = _
    simp_rw [heval]
    have hprod : (∫ p : Torus (newtonDim P) × Torus k, Real.log ‖torusEval Q p.1‖) =
        ∫ x : Torus (newtonDim P), ∫ _ : Torus k, Real.log ‖torusEval Q x‖ := by
      have hintQ : Integrable (fun x : Torus (newtonDim P) => Real.log ‖torusEval Q x‖) volume :=
        (log_integrable (by intro hQ0; rw [hQ0, map_zero] at hιQ; exact hP'_ne hιQ.symm)).1
      have hint_prod : Integrable (fun p : Torus (newtonDim P) × Torus k =>
          Real.log ‖torusEval Q p.1‖) (volume.prod volume) :=
        hintQ.comp_fst volume
      exact integral_prod _ hint_prod
    rw [hprod]
    simp_rw [integral_const, probReal_univ, one_smul]

/-! ### Part 3: Primitive Integral Weights and Unimodular Extension -/

/-- A weight `w : Fin r → ℤ` is primitive when its entries generate `ℤ` (equivalently gcd = 1). -/
def IsPrimitiveWeight {r : ℕ} (w : Fin r → ℤ) : Prop :=
  ∃ u : Fin r → ℤ, ∑ i : Fin r, w i * u i = 1

/-- Every nonzero integral vector `w : Fin r → ℤ` is a positive integer multiple of a primitive
integral weight `w'`. -/
theorem make_primitive {r : ℕ} {w : Fin r → ℤ} (hw : w ≠ 0) :
    ∃ (d : ℤ) (w' : Fin r → ℤ), 0 < d ∧ IsPrimitiveWeight w' ∧ ∀ i, w i = d * w' i := by
  let φ : (Fin r → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun u => ∑ i : Fin r, w i * u i
      map_add' := fun u v => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c u => by simp [mul_left_comm, mul_sum] }
  let I : Ideal ℤ := LinearMap.range φ
  let g := Submodule.IsPrincipal.generator I
  have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
  have hg_dvd : ∀ x ∈ I, g ∣ x := fun x hx => by
    have hspan : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
    exact Ideal.mem_span_singleton.mp (hspan.symm ▸ hx)
  have hw_mem : ∀ i : Fin r, w i ∈ I := fun i =>
    ⟨Pi.single i (1 : ℤ), by
      change ∑ j : Fin r, w j * (Pi.single i (1 : ℤ) : Fin r → ℤ) j = w i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact (h (mem_univ i)).elim⟩
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hw; ext i
    have := hg_dvd (w i) (hw_mem i)
    rwa [hg0, zero_dvd_iff] at this
  let d : ℤ := |g|
  have hd_pos : 0 < d := abs_pos.mpr hg_ne
  have hd_dvd : ∀ i : Fin r, d ∣ w i := fun i => by
    dsimp only [d]
    rcases abs_choice g with h | h <;> rw [h]
    · exact hg_dvd (w i) (hw_mem i)
    · exact neg_dvd.mpr (hg_dvd (w i) (hw_mem i))
  obtain ⟨u₀, hu₀⟩ := hg_mem
  let sgn : ℤ := if 0 ≤ g then 1 else -1
  have hsgn_g : sgn * g = d := by
    dsimp only [sgn, d]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let w' : Fin r → ℤ := fun i => w i / d
  have hw_eq : ∀ i, w i = d * w' i := fun i =>
    (Int.mul_ediv_cancel' (hd_dvd i)).symm
  refine ⟨d, w', hd_pos, ⟨fun i => sgn * u₀ i, ?_⟩, hw_eq⟩
  have hmul : d * (∑ i : Fin r, w' i * (sgn * u₀ i)) = d * 1 := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin r, d * (w' i * (sgn * u₀ i)) = sgn * (w i * u₀ i) := fun i => by
      rw [hw_eq i]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    change sgn * φ u₀ = d * 1
    rw [hu₀, hsgn_g, mul_one]
  exact mul_left_cancel₀ hd_pos.ne' hmul

/-- Any primitive integral weight `w : Fin (m + 1) → ℤ` extends to a unimodular automorphism
`e : Index (m + 1) ≃+ Index (m + 1)` with `ofLex (e u) 0 = ∑ i, w i * ofLex u i`. -/
theorem extend_primitive_weight {m : ℕ} {w : Fin (m + 1) → ℤ} (hw : IsPrimitiveWeight w) :
    ∃ e : Index (m + 1) ≃+ Index (m + 1),
      ∀ u : Index (m + 1), ofLex (e u) 0 = ∑ i : Fin (m + 1), w i * ofLex u i := by
  classical
  obtain ⟨u₀, hu₀⟩ := hw
  let φ : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun v => ∑ i : Fin (m + 1), w i * v i
      map_add' := fun u v => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c u => by simp [mul_left_comm, mul_sum] }
  have hφ_u₀ : φ u₀ = 1 := hu₀
  let K : Submodule ℤ (Fin (m + 1) → ℤ) := LinearMap.ker φ
  have : Module.Free ℤ K := Module.free_of_finite_type_torsion_free'
  -- Split `Fin (m + 1) → ℤ ≃ₗ[ℤ] ℤ × K`.
  let splitK : (Fin (m + 1) → ℤ) ≃ₗ[ℤ] ℤ × K :=
    { toFun := fun v =>
        (φ v, ⟨v - φ v • u₀, by
          change φ (v - φ v • u₀) = 0
          rw [map_sub, map_smul, hφ_u₀, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p => p.1 • u₀ + p.2.1
      left_inv := fun v => by simp
      right_inv := fun p => by
        apply Prod.ext
        · dsimp only
          rw [map_add, map_smul, hφ_u₀, smul_eq_mul, mul_one,
            show φ p.2.1 = 0 from p.2.2, add_zero]
        · apply Subtype.ext
          dsimp only
          have h1 : φ (p.1 • u₀ + p.2.1) = p.1 := by
            rw [map_add, map_smul, hφ_u₀, smul_eq_mul, mul_one,
              show φ p.2.1 = 0 from p.2.2, add_zero]
          rw [h1]; simp
      map_add' := fun u v => by
        apply Prod.ext
        · exact map_add φ u v
        · apply Subtype.ext
          change u + v - φ (u + v) • u₀ = (u - φ u • u₀) + (v - φ v • u₀)
          rw [map_add, add_smul]; abel
      map_smul' := fun c u => by
        apply Prod.ext
        · exact map_smul φ c u
        · apply Subtype.ext
          change c • u - φ (c • u) • u₀ = c • (u - φ u • u₀)
          rw [map_smul, smul_sub, smul_eq_mul, mul_smul] }
  have hrank : Module.finrank ℤ K = m := by
    have h1 := LinearEquiv.finrank_eq splitK
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at h1
    omega
  let bK := Module.finBasis ℤ K
  let finEq : Fin (Module.finrank ℤ K) ≃ Fin m := Fin.castOrderIso hrank |>.toEquiv
  let eK : K ≃ₗ[ℤ] (Fin m → ℤ) :=
    bK.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ finEq.symm)
  let consEquiv : ℤ × (Fin m → ℤ) ≃+ (Fin (m + 1) → ℤ) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun p => by ext <;> simp
      right_inv := fun v => by ext i; cases i using Fin.cases <;> simp [Fin.tail]
      map_add' := fun p q => by ext i; cases i using Fin.cases <;> simp }
  let lexEquiv : Index (m + 1) ≃+ (Fin (m + 1) → ℤ) :=
    { toFun := ofLex
      invFun := toLex
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e : Index (m + 1) ≃+ Index (m + 1) :=
    lexEquiv.trans <|
    splitK.toAddEquiv.trans <|
    ((AddEquiv.refl ℤ).prodCongr eK.toAddEquiv).trans <|
    consEquiv.trans lexEquiv.symm
  refine ⟨e, fun u => ?_⟩
  rfl

/-! ### Part 4: Vertex Coefficient Bound -/

/-- Dot product of a real weight `w : Fin s → ℝ` with an exponent `v : Index s`. -/
def dotW {s : ℕ} (w : Fin s → ℝ) (v : Index s) : ℝ :=
  ∑ i : Fin s, w i * (ofLex v i : ℝ)

lemma dotW_zero {s : ℕ} (w : Fin s → ℝ) : dotW w 0 = 0 := by
  unfold dotW
  simp [show ∀ i : Fin s, ofLex (0 : Index s) i = 0 from fun _ => rfl]

lemma dotW_add {s : ℕ} (w : Fin s → ℝ) (u v : Index s) :
    dotW w (u + v) = dotW w u + dotW w v := by
  simp only [dotW]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * ((ofLex u i + ofLex v i : ℤ) : ℝ) = _
  push_cast; ring

lemma dotW_sub {s : ℕ} (w : Fin s → ℝ) (u v : Index s) :
    dotW w (u - v) = dotW w u - dotW w v := by
  simp only [dotW]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * ((ofLex u i - ofLex v i : ℤ) : ℝ) = _
  push_cast; ring

lemma dotW_neg {s : ℕ} (w : Fin s → ℝ) (u : Index s) :
    dotW w (-u) = -dotW w u := by
  simp only [dotW, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * ((-ofLex u i : ℤ) : ℝ) = _
  push_cast; ring

lemma dotW_neg_left {s : ℕ} (w : Fin s → ℝ) (u : Index s) :
    dotW (-w) u = -dotW w u := by
  simp only [dotW, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dotW_continuous {s : ℕ} (v : Index s) : Continuous (fun w : Fin s → ℝ => dotW w v) := by
  unfold dotW
  fun_prop

/-- If `v ∈ P.coeff.support` is strictly minimized by an integral weight `w : Fin s → ℤ`,
then `Real.log |(P.coeff v : ℝ)| ≤ logMeasure P`. -/
theorem vertex_coeff_log_le {s : ℕ} {P : Laurent (Index s)} (_hP : P ≠ 0)
    {v : Index s} (hv : v ∈ P.coeff.support)
    {w : Fin s → ℤ} (hw : ∀ u ∈ P.coeff.support, u ≠ v → proj w v < proj w u) :
    Real.log |(P.coeff v : ℝ)| ≤ logMeasure P := by
  have hmin : ∀ u ∈ P.coeff.support, proj w v ≤ proj w u := fun u hu => by
    by_cases h : u = v
    · rw [h]
    · exact (hw u hu h).le
  have hcoeff0 : ∀ x : Torus s, ‖(fiber P w (proj w v) x).coeff 0‖ = |(P.coeff v : ℝ)| := fun x => by
    rw [fiber, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem v hv,
      Polynomial.coeff_C_mul_X_pow, sub_self, Int.toNat_zero, ite_eq_left rfl,
      norm_mul, char_norm, mul_one, Complex.norm_intCast]
    intro u hu huv
    have hlt := hw u hu huv
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have h1_le : 1 ≤ |(P.coeff v : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hv)
  -- For every `x : Torus s`, Jensen's inequality gives `log |P.coeff v| ≤ (1/(2π)) ∫_{0}^{2π} log |P(x + ray w t)| dt`.
  have hfiber_le : ∀ x : Torus s,
      Real.log |(P.coeff v : ℝ)| ≤
        (2 * π)⁻¹ * ∫ t, Real.log ‖torusEval P (x + ray w t)‖ ∂interval := fun x => by
    have hJ : |(P.coeff v : ℝ)| ≤ (fiber P w (proj w v) x).mahlerMeasure := by
      rw [← hcoeff0 x]
      simpa using Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (fiber P w (proj w v) x)
    have hlog := Real.log_le_log (by positivity) hJ
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Polynomial.logMahlerMeasure_def,
      circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)] at hlog
    have heq : (∫ t in Set.Ioc (0 : ℝ) (2 * π),
          Real.log ‖(fiber P w (proj w v) x).eval (circleMap 0 1 t)‖) =
        ∫ t, Real.log ‖torusEval P (x + ray w t)‖ ∂interval := by
      change (∫ t, Real.log ‖(fiber P w (proj w v) x).eval (circleMap 0 1 t)‖ ∂interval) = _
      congr 1; funext t; rw [fiber_value P w (proj w v) hmin]
    rwa [heq] at hlog
  -- Integrate `hfiber_le` over `x : Torus s` and swap via Fubini (`Boyd.Sparse.LogIntegrability` pattern).
  let g (x : Torus s) := Real.log ‖torusEval P x‖
  let f (p : Torus s × ℝ) := g (p.1 + ray w p.2)
  have hgm : Measurable g := (torusEval P).continuous.norm.measurable.log
  have hfm : Measurable f := hgm.comp (measurable_fst.add ((ray_cont w).measurable.comp measurable_snd))
  let C := ‖torusEval P‖
  have he (x : Torus s) :
      Integrable (fun t => f (x, t)) interval ∧
      (∫ t, ‖f (x, t)‖ ∂interval) ≤ interval.real Set.univ * (2 * C) := by
    unfold f g
    simp_rw [fiber_value P w (proj w v) hmin]
    apply fiber_estimate (by rw [hcoeff0 x]; exact h1_le) (norm_nonneg _)
    intro t
    rw [← fiber_value P w (proj w v) hmin]
    exact (Real.log_le_self (norm_nonneg _)).trans ((torusEval P).norm_coe_le_norm _)
  have hfi : Integrable f (volume.prod interval) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (he x).1, ?_⟩
    apply (integrable_const (interval.real Set.univ * (2 * C))).mono'
      hfm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (he x).2
  have havg_int : Integrable (fun x : Torus s => (2 * π)⁻¹ * ∫ t, f (x, t) ∂interval) volume :=
    hfi.integral_prod_left.const_mul _
  have hint_le := integral_mono (integrable_const (Real.log |(P.coeff v : ℝ)|)) havg_int hfiber_le
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, ← integral_prod _ hfi,
    integral_prod_symm _ hfi] at hint_le
  have hinner : ∀ t : ℝ, (∫ x : Torus s, f (x, t)) = logMeasure P := fun t => by
    change (∫ x : Torus s, g (x + ray w t)) = ∫ x : Torus s, g x
    exact integral_add_right_eq_self g (ray w t)
  simp_rw [hinner] at hint_le
  rw [integral_const, smul_eq_mul] at hint_le
  have hvol : interval.real Set.univ = 2 * π := by
    unfold interval
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hvol, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hint_le
  exact hint_le

private lemma denseRange_ratPi (n : ℕ) :
    DenseRange (fun q : Fin n → ℚ => fun i : Fin n => (q i : ℝ)) := by
  have h : Set.range (fun q : Fin n → ℚ => fun i : Fin n => (q i : ℝ)) =
      Set.univ.pi (fun _ : Fin n => Set.range ((↑) : ℚ → ℝ)) := by
    ext x
    simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨q, rfl⟩ i; exact ⟨q i, rfl⟩
    · intro h; choose q hq using h; exact ⟨q, funext hq⟩
  rw [DenseRange, h]
  exact dense_pi Set.univ fun _ _ => Rat.denseRange_cast

/-- If `logMeasure P < Real.log 2`, then every exposed vertex of `P` has coefficient `±1`. -/
theorem vertex_coeff_pm_one {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    (hlog : logMeasure P < Real.log 2)
    {v : Index s} (hv : v ∈ P.coeff.support)
    {w : Fin s → ℝ} (hw : ∀ u ∈ P.coeff.support, u ≠ v → dotW w v < dotW w u) :
    P.coeff v = 1 ∨ P.coeff v = -1 := by
  -- Approximate `w : Fin s → ℝ` by a rational weight `q : Fin s → ℚ`, then clear denominators to `wZ : Fin s → ℤ`.
  have hex_int : ∃ wZ : Fin s → ℤ, ∀ u ∈ P.coeff.support, u ≠ v → proj wZ v < proj wZ u := by
    have hopen : IsOpen { w' : Fin s → ℝ | ∀ u ∈ P.coeff.support, u ≠ v → dotW w' v < dotW w' u } := by
      have heq : { w' : Fin s → ℝ | ∀ u ∈ P.coeff.support, u ≠ v → dotW w' v < dotW w' u } =
          ⋂ u ∈ P.coeff.support.erase v, { w' : Fin s → ℝ | dotW w' v < dotW w' u } := by
        ext w'
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase]
        exact ⟨fun h u hu => h u hu.2 hu.1, fun h u hu hne => h u ⟨hne, hu⟩⟩
      rw [heq]
      exact isOpen_biInter_finset fun u _ =>
        isOpen_lt (dotW_continuous v) (dotW_continuous u)
    have hmem : w ∈ { w' : Fin s → ℝ | ∀ u ∈ P.coeff.support, u ≠ v → dotW w' v < dotW w' u } := hw
    obtain ⟨q, hq⟩ := (denseRange_ratPi s).exists_mem_open hopen ⟨w, hmem⟩
    let D : ℕ := ∏ i : Fin s, (q i).den
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ => (q i).pos
    let wZ : Fin s → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hwZ_eq : ∀ i, (wZ i : ℝ) = (D : ℝ) * (q i : ℝ) := fun i => by
      dsimp only [wZ]
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
      have hmul : ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := by
        exact_mod_cast (Rat.num_div_den (q i)).symm
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
      push_cast; rw [hrat]; field_simp [hden_ne]
      calc ((q i).num : ℝ) * ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ)
          = ((q i).num : ℝ) * (((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ)) := by ring
        _ = ((q i).num : ℝ) * (D : ℝ) := by rw [hmul]
    refine ⟨wZ, fun u hu huv => ?_⟩
    have hlt : dotW (fun i => (q i : ℝ)) v < dotW (fun i => (q i : ℝ)) u := hq u hu huv
    have hmul := mul_lt_mul_of_pos_left hlt hD_pos
    have hcast : ∀ x : Index s, (D : ℝ) * dotW (fun i => (q i : ℝ)) x = (proj wZ x : ℝ) := fun x => by
      simp only [dotW, proj, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← hwZ_eq i, mul_comm]
    rw [hcast v, hcast u] at hmul
    exact_mod_cast hmul
  obtain ⟨wZ, hwZ⟩ := hex_int
  have hle := vertex_coeff_log_le hP hv hwZ
  have hlt : Real.log |(P.coeff v : ℝ)| < Real.log 2 := hle.trans_lt hlog
  have habs_pos : 0 < |(P.coeff v : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
  have habs_lt : |(P.coeff v : ℝ)| < 2 := (Real.log_lt_log_iff habs_pos (by norm_num)).mp hlt
  have habs_int : |P.coeff v| < 2 := by exact_mod_cast habs_lt
  have hbounds := abs_lt.mp habs_int
  have hne0 : P.coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  omega

/-! ### Part 5: Faces, Matching, and Draft 27 Lemma `le:geo` -/

/-- Minimum `w`-weight on the support of `P` (`0` if `P = 0`). -/
def minWeight {s : ℕ} (w : Fin s → ℝ) (P : Laurent (Index s)) : ℝ :=
  if h : P.coeff.support.Nonempty then P.coeff.support.inf' h (dotW w) else 0

/-- The face polynomial `P_w` of `P` minimizing `dotW w`. -/
def facePoly {s : ℕ} (w : Fin s → ℝ) (P : Laurent (Index s)) : Laurent (Index s) :=
  AddMonoidAlgebra.ofCoeff (P.coeff.filter (fun v => dotW w v = minWeight w P))

lemma minWeight_le {s : ℕ} (w : Fin s → ℝ) {P : Laurent (Index s)}
    {v : Index s} (hv : v ∈ P.coeff.support) :
    minWeight w P ≤ dotW w v := by
  have hne : P.coeff.support.Nonempty := ⟨v, hv⟩
  simp only [minWeight, dite_eq_left hne]
  exact Finset.inf'_le (dotW w) hv

lemma exists_mem_minWeight {s : ℕ} (w : Fin s → ℝ) {P : Laurent (Index s)} (hP : P ≠ 0) :
    ∃ v ∈ P.coeff.support, dotW w v = minWeight w P := by
  have hne : P.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hP (AddMonoidAlgebra.ext h))
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image P.coeff.support (dotW w) hne
  refine ⟨v, hv, le_antisymm ?_ (minWeight_le w hv)⟩
  simp only [minWeight, dite_eq_left hne]
  exact Finset.le_inf' hne _ fun u hu => hmin u hu

lemma minWeight_continuous {s : ℕ} (P : Laurent (Index s)) :
    Continuous (fun w : Fin s → ℝ => minWeight w P) := by
  unfold minWeight
  split_ifs with hne
  · generalize P.coeff.support = S at hne ⊢
    induction hne using Finset.Nonempty.cons_induction with
    | singleton a =>
      have h1 : ∀ w : Fin s → ℝ,
          Finset.inf' ({a} : Finset (Index s)) (Finset.singleton_nonempty a) (dotW w) = dotW w a :=
        fun w => Finset.inf'_singleton (dotW w)
      simp_rw [h1]
      exact dotW_continuous a
    | cons a t ha ht ih =>
      have h1 : ∀ w : Fin s → ℝ,
          Finset.inf' (Finset.cons a t ha) (ht.mono (Finset.subset_cons ha)) (dotW w) =
            min (dotW w a) (Finset.inf' t ht (dotW w)) :=
        fun w => Finset.inf'_cons (H := ht) (f := dotW w)
      simp_rw [h1]
      exact (dotW_continuous a).min ih
  · exact continuous_const

lemma facePoly_coeff {s : ℕ} (w : Fin s → ℝ) (P : Laurent (Index s)) (v : Index s) :
    (facePoly w P).coeff v = if dotW w v = minWeight w P then P.coeff v else 0 := by
  unfold facePoly
  exact Finsupp.filter_apply (fun u => dotW w u = minWeight w P) P.coeff v

lemma facePoly_support {s : ℕ} (w : Fin s → ℝ) (P : Laurent (Index s)) :
    (facePoly w P).coeff.support = P.coeff.support.filter (fun v => dotW w v = minWeight w P) := by
  ext v
  simp only [Finsupp.mem_support_iff, facePoly_coeff, mem_filter]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma facePoly_ne_zero {s : ℕ} (w : Fin s → ℝ) {P : Laurent (Index s)} (hP : P ≠ 0) :
    facePoly w P ≠ 0 := by
  obtain ⟨v, hv, hmin⟩ := exists_mem_minWeight w hP
  intro h0
  have hc := congrArg (fun R : Laurent (Index s) => R.coeff v) h0
  rw [facePoly_coeff, ite_eq_left_iff.mpr fun h => absurd hmin h] at hc
  exact Finsupp.mem_support_iff.mp hv hc

lemma minWeight_single_mul {s : ℕ} (w : Fin s → ℝ) {c : ℤ} (hc : c ≠ 0)
    (u : Index s) {P : Laurent (Index s)} (hP : P ≠ 0) :
    minWeight w (AddMonoidAlgebra.single u c * P) = dotW w u + minWeight w P := by
  have hPne : P.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hP (AddMonoidAlgebra.ext h))
  have hQne : (AddMonoidAlgebra.single u c * P).coeff.support.Nonempty := by
    rw [single_mul_support hc]; exact hPne.image _
  simp only [minWeight, dite_eq_left hPne, dite_eq_left hQne]
  apply le_antisymm
  · obtain ⟨v, hv, hv_min⟩ := exists_mem_minWeight w hP
    simp only [minWeight, dite_eq_left hPne] at hv_min
    have hmem : u + v ∈ (AddMonoidAlgebra.single u c * P).coeff.support := by
      rw [single_mul_support hc]; exact mem_image.mpr ⟨v, hv, rfl⟩
    calc (AddMonoidAlgebra.single u c * P).coeff.support.inf' hQne (dotW w)
        ≤ dotW w (u + v) := Finset.inf'_le (dotW w) hmem
      _ = dotW w u + dotW w v := dotW_add w u v
      _ = dotW w u + P.coeff.support.inf' hPne (dotW w) := by rw [hv_min]
  · refine Finset.le_inf' hQne _ fun x hx => ?_
    rw [single_mul_support hc, mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [dotW_add]
    exact add_le_add le_rfl (Finset.inf'_le (dotW w) hv)

lemma facePoly_single_mul {s : ℕ} (w : Fin s → ℝ) {c : ℤ} (hc : c ≠ 0)
    (u : Index s) {P : Laurent (Index s)} (hP : P ≠ 0) :
    facePoly w (AddMonoidAlgebra.single u c * P) = AddMonoidAlgebra.single u c * facePoly w P := by
  ext v
  rw [facePoly_coeff, single_mul_coeff, single_mul_coeff, facePoly_coeff,
    minWeight_single_mul w hc u hP]
  have hiff : dotW w v = dotW w u + minWeight w P ↔ dotW w (v - u) = minWeight w P := by
    rw [dotW_sub]; constructor <;> intro h <;> linarith
  by_cases h : dotW w v = dotW w u + minWeight w P
  · rw [ite_eq_left_iff.mpr fun hc => absurd h hc,
      ite_eq_left_iff.mpr fun hc => absurd (hiff.mp h) hc]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h,
      ite_eq_right_iff.mpr fun hc => absurd (hiff.mpr hc) h, mul_zero]

lemma facePoly_invert {s : ℕ} (w : Fin s → ℝ) {P : Laurent (Index s)} (hP : P ≠ 0) :
    facePoly w (FirstLimit.Sparse.invert P) = FirstLimit.Sparse.invert (facePoly (-w) P) := by
  have hmin : minWeight w (FirstLimit.Sparse.invert P) = minWeight (-w) P := by
    have hPne : P.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h => hP (AddMonoidAlgebra.ext h))
    have hIne : (FirstLimit.Sparse.invert P).coeff.support.Nonempty := by
      rw [invert_support]; exact hPne.image _
    simp only [minWeight, dite_eq_left hPne, dite_eq_left hIne]
    apply le_antisymm
    · refine Finset.le_inf' hPne _ fun u hu => ?_
      have hmem : -u ∈ (FirstLimit.Sparse.invert P).coeff.support := by
        rw [invert_support]; exact mem_image.mpr ⟨u, hu, rfl⟩
      have h1 := Finset.inf'_le (dotW w) hmem
      rwa [dotW_neg, ← dotW_neg_left] at h1
    · refine Finset.le_inf' hIne _ fun u hu => ?_
      rw [invert_support, mem_image] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [dotW_neg, ← dotW_neg_left]
      exact Finset.inf'_le (dotW (-w)) hv
  ext v
  rw [facePoly_coeff, invert_coeff, invert_coeff, facePoly_coeff, hmin,
    dotW_neg_left, ← dotW_neg, neg_neg]

lemma facePoly_refine_nhds {s : ℕ} (w : Fin s → ℝ) {P : Laurent (Index s)} (hP : P ≠ 0) :
    ∀ᶠ w' in 𝓝 w, facePoly w' P = facePoly w' (facePoly w P) ∧
      minWeight w' P = minWeight w' (facePoly w P) := by
  have hF_ne : facePoly w P ≠ 0 := facePoly_ne_zero w hP
  obtain ⟨v₀, hv₀_supp, hv₀_min⟩ := exists_mem_minWeight w hP
  have hv₀_F : v₀ ∈ (facePoly w P).coeff.support := by
    rw [facePoly_support, mem_filter]; exact ⟨hv₀_supp, hv₀_min⟩
  let S_out := P.coeff.support.filter (fun u => dotW w u ≠ minWeight w P)
  have hopen : IsOpen { w' : Fin s → ℝ |
      ∀ u ∈ S_out, ∀ v ∈ (facePoly w P).coeff.support, dotW w' v < dotW w' u } := by
    have heq : { w' : Fin s → ℝ |
        ∀ u ∈ S_out, ∀ v ∈ (facePoly w P).coeff.support, dotW w' v < dotW w' u } =
        ⋂ u ∈ S_out, ⋂ v ∈ (facePoly w P).coeff.support, { w' | dotW w' v < dotW w' u } := by
      ext w'; simp
    rw [heq]
    exact isOpen_biInter_finset fun u _ => isOpen_biInter_finset fun v _ =>
      isOpen_lt (dotW_continuous v) (dotW_continuous u)
  have hw_mem : w ∈ { w' : Fin s → ℝ |
      ∀ u ∈ S_out, ∀ v ∈ (facePoly w P).coeff.support, dotW w' v < dotW w' u } := by
    intro u hu v hv
    rw [mem_filter] at hu
    rw [facePoly_support, mem_filter] at hv
    rw [hv.2]
    exact lt_of_le_of_ne (minWeight_le w hu.1) (Ne.symm hu.2)
  filter_upwards [hopen.mem_nhds hw_mem] with w' hw'
  have hmin_eq : minWeight w' P = minWeight w' (facePoly w P) := by
    apply le_antisymm
    · obtain ⟨v, hv, hvm⟩ := exists_mem_minWeight w' hF_ne
      rw [← hvm]
      rw [facePoly_support, mem_filter] at hv
      exact minWeight_le w' hv.1
    · obtain ⟨u, hu, hum⟩ := exists_mem_minWeight w' hP
      by_cases hface : dotW w u = minWeight w P
      · rw [← hum]
        exact minWeight_le w' (by rw [facePoly_support, mem_filter]; exact ⟨hu, hface⟩)
      · exfalso
        have hlt := hw' u (mem_filter.mpr ⟨hu, hface⟩) v₀ hv₀_F
        have hle := minWeight_le w' hv₀_supp
        linarith
  refine ⟨?_, hmin_eq⟩
  ext u
  rw [facePoly_coeff, facePoly_coeff, facePoly_coeff, ← hmin_eq]
  by_cases h1 : dotW w' u = minWeight w' P
  · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1 h]
    by_cases h2 : dotW w u = minWeight w P
    · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
    · by_cases hu : u ∈ P.coeff.support
      · exfalso
        have hlt := hw' u (mem_filter.mpr ⟨hu, h2⟩) v₀ hv₀_F
        have hle := minWeight_le w' hv₀_supp
        linarith
      · rw [Finsupp.notMem_support_iff.mp hu, ite_self]
  · rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h1]

lemma facePoly_add_small {s : ℕ} (w u : Fin s → ℝ) {P : Laurent (Index s)} (hP : P ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, facePoly (w + δ • u) P = facePoly u (facePoly w P) := by
  have hcont : Continuous (fun δ : ℝ => w + δ • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun δ : ℝ => w + δ • u) (𝓝[>] 0) (𝓝 w) := by
    have h1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h1
  filter_upwards [htend (facePoly_refine_nhds w hP), self_mem_nhdsWithin] with δ ⟨hface, _⟩ hδ
  rw [hface]
  -- On `supp (facePoly w P)`, `dotW w v` is constant `= minWeight w P`, so `dotW (w + δ • u) v = c + δ * dotW u v`.
  have hF_ne : facePoly w P ≠ 0 := facePoly_ne_zero w hP
  have hconst : ∀ v ∈ (facePoly w P).coeff.support,
      dotW (w + δ • u) v = minWeight w P + δ * dotW u v := fun v hv => by
    rw [facePoly_support, mem_filter] at hv
    have hlin : dotW (w + δ • u) v = dotW w v + δ * dotW u v := by
      simp only [dotW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, Finset.mul_sum]
    rw [hlin, hv.2]
  have hmin : minWeight (w + δ • u) (facePoly w P) =
      minWeight w P + δ * minWeight u (facePoly w P) := by
    apply le_antisymm
    · obtain ⟨v, hv, hvm⟩ := exists_mem_minWeight u hF_ne
      calc minWeight (w + δ • u) (facePoly w P)
          ≤ dotW (w + δ • u) v := minWeight_le _ hv
        _ = minWeight w P + δ * dotW u v := hconst v hv
        _ = minWeight w P + δ * minWeight u (facePoly w P) := by rw [hvm]
    · obtain ⟨v, hv, hvm⟩ := exists_mem_minWeight (w + δ • u) hF_ne
      rw [← hvm, hconst v hv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (minWeight_le u hv) hδ.le)
  ext v
  conv_lhs => rw [facePoly_coeff]
  conv_rhs => rw [facePoly_coeff]
  by_cases hv : v ∈ (facePoly w P).coeff.support
  · rw [hconst v hv, hmin]
    have hiff : minWeight w P + δ * dotW u v = minWeight w P + δ * minWeight u (facePoly w P) ↔
        dotW u v = minWeight u (facePoly w P) := by
      constructor
      · intro h; exact mul_left_cancel₀ hδ.ne' (add_left_cancel h)
      · intro h; rw [h]
    by_cases h : dotW u v = minWeight u (facePoly w P)
    · rw [ite_eq_left_iff.mpr fun hc => absurd (hiff.mpr h) hc,
        ite_eq_left_iff.mpr fun hc => absurd h hc]
    · rw [ite_eq_right_iff.mpr fun hc => absurd (hiff.mp hc) h,
        ite_eq_right_iff.mpr fun hc => absurd hc h]
  · rw [Finsupp.notMem_support_iff.mp hv, ite_self, ite_self]

/-- Matching condition (eq:match) at a real weight `w`: `P_w = (single v ε * invert P)_w`. -/
def IsMatchedAt {s : ℕ} (P : Laurent (Index s)) (w : Fin s → ℝ) (ε : ℤ) (v : Index s) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ facePoly w P = facePoly w (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P)

def IsMatched {s : ℕ} (P : Laurent (Index s)) (w : Fin s → ℝ) : Prop :=
  ∃ (ε : ℤ) (v : Index s), IsMatchedAt P w ε v

lemma isMatchedAt_unique {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {w : Fin s → ℝ} {ε₁ ε₂ : ℤ} {v₁ v₂ : Index s}
    (h1 : IsMatchedAt P w ε₁ v₁) (h2 : IsMatchedAt P w ε₂ v₂) :
    ε₁ = ε₂ ∧ v₁ = v₂ := by
  have hinv_ne : FirstLimit.Sparse.invert P ≠ 0 := fun h => by
    have := congrArg FirstLimit.Sparse.invert h
    rw [invert_involutive, map_zero] at this; exact hP this
  have hF_ne : facePoly w (FirstLimit.Sparse.invert P) ≠ 0 := facePoly_ne_zero w hinv_ne
  have hε₁ : ε₁ ≠ 0 := by rcases h1.1 with rfl | rfl <;> norm_num
  have hε₂ : ε₂ ≠ 0 := by rcases h2.1 with rfl | rfl <;> norm_num
  have heq : AddMonoidAlgebra.single v₁ ε₁ * facePoly w (FirstLimit.Sparse.invert P) =
      AddMonoidAlgebra.single v₂ ε₂ * facePoly w (FirstLimit.Sparse.invert P) := by
    rw [← facePoly_single_mul w hε₁ v₁ hinv_ne, ← facePoly_single_mul w hε₂ v₂ hinv_ne,
      ← h1.2, ← h2.2]
  have hs : AddMonoidAlgebra.single v₁ ε₁ = (AddMonoidAlgebra.single v₂ ε₂ : Laurent (Index s)) :=
    mul_right_cancel₀ hF_ne heq
  have hv : v₁ = v₂ := by
    by_contra hne
    have hc := congrArg (fun R : Laurent (Index s) => R.coeff v₁) hs
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, ite_eq_left rfl, ite_eq_right_iff.mpr fun h => absurd h hne] at hc
    exact hε₁ hc
  subst hv
  have hc := congrArg (fun R : Laurent (Index s) => R.coeff v₁) hs
  simp [AddMonoidAlgebra.coeff_single] at hc
  exact ⟨hc, rfl⟩

lemma isMatchedAt_neg {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {w : Fin s → ℝ} {ε : ℤ} {v : Index s} (h : IsMatchedAt P w ε v) :
    IsMatchedAt P (-w) ε v := by
  have hinv_ne : FirstLimit.Sparse.invert P ≠ 0 := fun h0 => by
    have := congrArg FirstLimit.Sparse.invert h0
    rw [invert_involutive, map_zero] at this; exact hP this
  have hε : ε ≠ 0 := by rcases h.1 with rfl | rfl <;> norm_num
  refine ⟨h.1, ?_⟩
  have h1 : facePoly w P = AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert (facePoly (-w) P) := by
    rw [h.2, facePoly_single_mul w hε v hinv_ne, facePoly_invert w hP]
  have h2 := congrArg FirstLimit.Sparse.invert h1
  rw [map_mul, invert_single, invert_involutive] at h2
  have h3 := congrArg (AddMonoidAlgebra.single v ε * ·) h2
  rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
    show ε * ε = 1 by rcases h.1 with rfl | rfl <;> norm_num,
    show (AddMonoidAlgebra.single (0 : Index s) (1 : ℤ) : Laurent (Index s)) = 1 from rfl,
    one_mul] at h3
  rw [← h3, facePoly_single_mul (-w) hε v hinv_ne, facePoly_invert (-w) hP, neg_neg]

lemma minWeight_eq_of_isMatchedAt {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {w : Fin s → ℝ} {ε : ℤ} {v : Index s} (h : IsMatchedAt P w ε v) :
    minWeight w P = minWeight w (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) := by
  obtain ⟨u, hu_supp, hu_min⟩ := exists_mem_minWeight w hP
  have hu_F : u ∈ (facePoly w P).coeff.support := by
    rw [facePoly_support, mem_filter]; exact ⟨hu_supp, hu_min⟩
  rw [h.2, facePoly_support, mem_filter] at hu_F
  exact hu_min.symm.trans hu_F.2

open Classical in
/-- The jump function `J(w)` from `First_Limit.tex` Section 2. -/
def jumpFn {s : ℕ} (P : Laurent (Index s)) (w : Fin s → ℝ) : ℝ :=
  if h : IsMatched P w then
    minWeight w (P - AddMonoidAlgebra.single h.choose_spec.choose h.choose * FirstLimit.Sparse.invert P) -
      minWeight w P
  else 0

lemma jumpFn_eq_of_isMatchedAt {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {w : Fin s → ℝ} {ε : ℤ} {v : Index s} (h : IsMatchedAt P w ε v) :
    jumpFn P w = minWeight w (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) -
      minWeight w P := by
  have hm : IsMatched P w := ⟨ε, v, h⟩
  simp only [jumpFn, dite_eq_left hm]
  have huniq := isMatchedAt_unique hP hm.choose_spec.choose_spec h
  have hsing : AddMonoidAlgebra.single hm.choose_spec.choose hm.choose =
      (AddMonoidAlgebra.single v ε : Laurent (Index s)) := by
    have aux : ∀ (a₁ a₂ : ℤ) (b₁ b₂ : Index s), a₁ = a₂ → b₁ = b₂ →
        AddMonoidAlgebra.single b₁ a₁ = (AddMonoidAlgebra.single b₂ a₂ : Laurent (Index s)) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact aux _ _ _ _ huniq.1 huniq.2
  rw [hsing]

lemma jumpFn_pos_of_isMatchedAt {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P)) (hdim : 1 ≤ newtonDim P)
    {w : Fin s → ℝ} {ε : ℤ} {v : Index s} (h : IsMatchedAt P w ε v) :
    0 < jumpFn P w := by
  rw [jumpFn_eq_of_isMatchedAt hP h]
  let L := AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P
  have hdiff_ne : P - L ≠ 0 := by
    intro h0
    have hPL : P = L := sub_eq_zero.mp h0
    have hdvd : P ∣ FirstLimit.Sparse.invert P := by
      refine ⟨AddMonoidAlgebra.single (-v) ε, ?_⟩
      change FirstLimit.Sparse.invert P = P * AddMonoidAlgebra.single (-v) ε
      conv_rhs => rw [hPL]
      calc FirstLimit.Sparse.invert P
          = FirstLimit.Sparse.invert P * (AddMonoidAlgebra.single v ε * AddMonoidAlgebra.single (-v) ε) := by
            rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel,
              show ε * ε = 1 by rcases h.1 with rfl | rfl <;> norm_num,
              show (AddMonoidAlgebra.single (0 : Index s) (1 : ℤ) : Laurent (Index s)) = 1 from rfl,
              mul_one]
        _ = (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) * AddMonoidAlgebra.single (-v) ε := by ring
    have hu : IsUnit P := hcop dvd_rfl hdvd
    have h0dim := newtonDim_eq_zero_of_isUnit hu
    omega
  obtain ⟨u, hu_supp, hu_min⟩ := exists_mem_minWeight w hdiff_ne
  rw [← hu_min, sub_pos]
  have hminL : minWeight w L = minWeight w P := (minWeight_eq_of_isMatchedAt hP h).symm
  have hge : minWeight w P ≤ dotW w u := by
    by_cases huP : u ∈ P.coeff.support
    · exact minWeight_le w huP
    · have huL : u ∈ L.coeff.support := by
        rw [Finsupp.mem_support_iff] at hu_supp ⊢
        have hc : (P - L).coeff u = P.coeff u - L.coeff u := rfl
        rw [hc, Finsupp.notMem_support_iff.mp huP, zero_sub, neg_ne_zero] at hu_supp
        exact hu_supp
      rw [← hminL]; exact minWeight_le w huL
  refine lt_of_le_of_ne hge ?_
  intro heq
  have hcP : (facePoly w P).coeff u = P.coeff u := by
    rw [facePoly_coeff, ite_eq_left_iff.mpr fun h0 => absurd heq.symm h0]
  have hcL : (facePoly w L).coeff u = L.coeff u := by
    rw [facePoly_coeff, hminL, ite_eq_left_iff.mpr fun h0 => absurd heq.symm h0]
  have hface_eq : P.coeff u = L.coeff u := by
    rw [← hcP, ← hcL, h.2]
  have hsub0 : (P - L).coeff u = 0 := by
    change P.coeff u - L.coeff u = 0; omega
  exact Finsupp.mem_support_iff.mp hu_supp hsub0

lemma jumpFn_nonneg {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P)) (hdim : 1 ≤ newtonDim P)
    (w : Fin s → ℝ) :
    0 ≤ jumpFn P w := by
  by_cases hm : IsMatched P w
  · obtain ⟨ε, v, h⟩ := hm
    exact (jumpFn_pos_of_isMatchedAt hP hcop hdim h).le
  · simp [jumpFn, dite_eq_right hm]

lemma isMatchedAt_nhds {s : ℕ} {P : Laurent (Index s)} (hP : P ≠ 0)
    {w : Fin s → ℝ} {ε : ℤ} {v : Index s} (h : IsMatchedAt P w ε v) :
    ∀ᶠ w' in 𝓝 w, IsMatchedAt P w' ε v := by
  have hL_ne : AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P ≠ 0 := by
    intro h0
    have hF := facePoly_ne_zero w hP
    rw [h.2, h0] at hF
    exact hF (by ext u; simp [facePoly_coeff])
  filter_upwards [facePoly_refine_nhds w hP, facePoly_refine_nhds w hL_ne] with w' h1 h2
  refine ⟨h.1, ?_⟩
  rw [h1.1, h2.1, h.2]

/-- Continuity of `jumpFn P` on all of `Fin s → ℝ`. -/
theorem continuous_jumpFn {s : ℕ} {P : Laurent (Index s)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P)) (hdim : 1 ≤ newtonDim P) :
    Continuous (jumpFn P) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hm : IsMatched P w
  · obtain ⟨ε, v, h⟩ := hm
    have hcont : ContinuousAt
        (fun w' => minWeight w' (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) -
          minWeight w' P) w :=
      ((minWeight_continuous _).sub (minWeight_continuous P)).continuousAt
    refine hcont.congr ?_
    filter_upwards [isMatchedAt_nhds hP h] with w' hw'
    exact (jumpFn_eq_of_isMatchedAt hP hw').symm
  · -- At an unmatched `w`, `jumpFn P w = 0`. Every matching pair `(ε, v)` lies in a finite set.
    have hjw : jumpFn P w = 0 := by simp [jumpFn, dite_eq_right hm]
    rw [ContinuousAt, hjw, Metric.tendsto_nhds]
    intro δ hδ
    let cand : Finset (ℤ × Index s) :=
      ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ) ×ˢ
        (P.coeff.support ×ˢ P.coeff.support).image (fun p => p.1 + p.2)
    have hcand : ∀ w' ε v, IsMatchedAt P w' ε v → (ε, v) ∈ cand := by
      intro w' ε v h'
      refine Finset.mem_product.mpr ⟨by rcases h'.1 with rfl | rfl <;> simp, ?_⟩
      obtain ⟨u₁, hu₁_supp, hu₁_min⟩ := exists_mem_minWeight w' hP
      have hu₁_F : u₁ ∈ (facePoly w' P).coeff.support := by
        rw [facePoly_support, mem_filter]; exact ⟨hu₁_supp, hu₁_min⟩
      rw [h'.2, facePoly_support, mem_filter] at hu₁_F
      have hε : ε ≠ 0 := by rcases h'.1 with rfl | rfl <;> norm_num
      rw [single_mul_support hε, mem_image] at hu₁_F
      obtain ⟨x, hx, hxu⟩ := hu₁_F.1
      rw [invert_support, mem_image] at hx
      obtain ⟨u₂, hu₂, rfl⟩ := hx
      refine mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁_supp, hu₂⟩, ?_⟩
      dsimp only
      have : v + (-u₂) = u₁ := hxu
      calc u₁ + u₂ = (v + -u₂) + u₂ := by rw [this]
        _ = v := by abel
    have hper : ∀ p ∈ cand, ∀ᶠ w' in 𝓝 w, IsMatchedAt P w' p.1 p.2 → jumpFn P w' < δ := by
      intro ⟨ε, v⟩ hp
      by_cases hε : ε = 1 ∨ ε = -1
      · let L := AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P
        have hnot : facePoly w P ≠ facePoly w L := fun heq => hm ⟨ε, v, hε, heq⟩
        by_cases hmin_eq : minWeight w P = minWeight w L
        · -- Faces have equal minWeight at `w` but differ, so there is `u` with `(P - L).coeff u ≠ 0` and `dotW w u = minWeight w P`.
          have hex_u : ∃ u, (P - L).coeff u ≠ 0 ∧ dotW w u = minWeight w P := by
            by_contra hall
            push Not at hall
            apply hnot
            ext u
            rw [facePoly_coeff, facePoly_coeff, ← hmin_eq]
            split_ifs with hu
            · have h0 : (P - L).coeff u = 0 := by
                by_contra hne; exact hall u hne hu
              change P.coeff u - L.coeff u = 0 at h0; omega
            · rfl
          obtain ⟨u, hu_ne, hu_min⟩ := hex_u
          have hu_supp : u ∈ (P - L).coeff.support := Finsupp.mem_support_iff.mpr hu_ne
          have hcont : ContinuousAt (fun w' => dotW w' u - minWeight w' P) w :=
            ((dotW_continuous u).sub (minWeight_continuous P)).continuousAt
          have hlt0 : dotW w u - minWeight w P < δ := by linarith
          filter_upwards [hcont.eventually (gt_mem_nhds hlt0)] with w' hw' hm'
          rw [jumpFn_eq_of_isMatchedAt hP hm']
          have hle : minWeight w' (P - L) ≤ dotW w' u := minWeight_le w' hu_supp
          linarith
        · -- `minWeight w P ≠ minWeight w L`, so near `w` they stay unequal, hence not matched.
          have hcont : ContinuousAt (fun w' => minWeight w' P - minWeight w' L) w :=
            ((minWeight_continuous P).sub (minWeight_continuous L)).continuousAt
          have hne0 : minWeight w P - minWeight w L ≠ 0 := sub_ne_zero.mpr hmin_eq
          filter_upwards [hcont.eventually (isOpen_ne.mem_nhds hne0)] with w' hw' hm'
          exfalso
          exact hw' (sub_eq_zero.mpr (minWeight_eq_of_isMatchedAt hP hm'))
      · exact Eventually.of_forall fun w' hm' => (hε hm'.1).elim
    have hall : ∀ᶠ w' in 𝓝 w, ∀ p ∈ cand, IsMatchedAt P w' p.1 p.2 → jumpFn P w' < δ :=
      (Finset.eventually_all cand).mpr hper
    filter_upwards [hall] with w' hw'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jumpFn_nonneg hP hcop hdim w')]
    by_cases hm' : IsMatched P w'
    · obtain ⟨ε, v, h'⟩ := hm'
      exact hw' (ε, v) (hcand w' ε v h') h'
    · simp only [jumpFn, dite_eq_right hm']; exact hδ

/-- Generic weights exist avoiding finitely many nonzero hyperplanes. -/
private lemma exists_avoiding_hyperplanes {r : ℕ} (S : Finset (Index r))
    (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ w : Fin r → ℝ, ∀ v ∈ S, dotW w v ≠ 0 := by
  classical
  let poly : Index r → Polynomial ℝ := fun v =>
    ∑ i : Fin r, Polynomial.C (ofLex v i : ℝ) * Polynomial.X ^ i.1
  have hpoly_ne : ∀ v ∈ S, poly v ≠ 0 := by
    intro v hv hp0
    apply hS v hv
    apply ofLex.injective; ext i
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff i.1) hp0
    change (∑ j : Fin r, Polynomial.C (ofLex v j : ℝ) * Polynomial.X ^ j.1).coeff i.1 = 0 at hc
    rw [Polynomial.finsetSum_coeff] at hc
    rw [Finset.sum_eq_single i] at hc
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hc
      exact_mod_cast hc
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hne]
    · intro h; exact (h (mem_univ i)).elim
  have hpoly_eval : ∀ (v : Index r) (t : ℝ),
      (poly v).eval t = dotW (fun i : Fin r => t ^ i.1) v := fun v t => by
    change (Polynomial.evalRingHom t) (∑ j : Fin r, Polynomial.C (ofLex v j : ℝ) * Polynomial.X ^ j.1) = _
    rw [map_sum]
    unfold dotW
    refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.eval t (Polynomial.C (ofLex v i : ℝ) * Polynomial.X ^ i.1) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  let bad : Finset ℝ := S.biUnion (fun v => (poly v).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun i : Fin r => t ^ i.1, fun v hv h0 => ?_⟩
  apply ht
  refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne v hv), Polynomial.IsRoot.def, hpoly_eval]
  exact h0

/-- Any real weight `w` satisfying finitely many homogeneous rational linear equations `dotW w e = 0`
and strict rational linear inequalities `dotW w g > 0` can be replaced by a nonzero rational weight
satisfying the exact same equations and strict inequalities. -/
private lemma exists_rat_solution_of_real {r : ℕ}
    (E G : Finset (Index r)) {w : Fin r → ℝ}
    (hE : ∀ e ∈ E, dotW w e = 0) (hG : ∀ g ∈ G, 0 < dotW w g) :
    ∃ q : Fin r → ℚ, (∀ e ∈ E, dotW (fun i => (q i : ℝ)) e = 0) ∧
      (∀ g ∈ G, 0 < dotW (fun i => (q i : ℝ)) g) := by
  classical
  -- Rational linear subspace `V = { q : Fin r → ℚ | ∀ e ∈ E, ∑ i, q i * e_i = 0 }`.
  let φQ : (Fin r → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun q e => ∑ i : Fin r, q i * (ofLex e.1 i : ℚ)
      map_add' := fun u v => by ext e; simp [add_mul, sum_add_distrib]
      map_smul' := fun c u => by ext e; simp [mul_assoc, mul_sum] }
  let V : Submodule ℚ (Fin r → ℚ) := LinearMap.ker φQ
  -- Real linear subspace `W = { x : Fin r → ℝ | ∀ e ∈ E, dotW x e = 0 }`.
  let φR : (Fin r → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun x e => dotW x e.1
      map_add' := fun u v => by ext e; simp [dotW, add_mul, sum_add_distrib]
      map_smul' := fun c u => by ext e; simp [dotW, mul_assoc, mul_sum] }
  let W : Submodule ℝ (Fin r → ℝ) := LinearMap.ker φR
  have hwW : w ∈ W := by
    change φR w = 0; ext e; exact hE e.1 e.2
  -- Show `W` is spanned over `ℝ` by `cast '' V`: pick a `ℚ`-basis of `V` and a `ℚ`-basis of `range φQ`,
  -- or simpler: compare dimensions! `rank(φQ) = rank(φR)`? Even simpler: `φQ` has `ℚ`-basis of `V`
  -- of size `d` AND `ℚ`-basis of `ker` of the transpose = `W`!
  -- Specifically: extend a `ℚ`-basis `bV` of `V` to a `ℚ`-basis `bAll` of `Fin r → ℚ`;
  -- then `bAll` cast to `ℝ` is an `ℝ`-basis of `Fin r → ℝ`, and `φR` is injective on the complement!
  let bV := Module.finBasis ℚ V
  let d := Module.finrank ℚ V
  obtain ⟨U, hVU⟩ := Submodule.exists_isCompl V
  let bU := Module.finBasis ℚ U
  let dU := Module.finrank ℚ U
  have hcast_inj : ∀ {n m : ℕ} (f : Fin n → (Fin m → ℚ)),
      LinearIndependent ℚ f → LinearIndependent ℝ (fun j i => (f j i : ℝ)) := by
    intro n m f hf
    let F : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
      { toFun := fun c => ∑ j : Fin n, c j • f j
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
    have hF_ker : LinearMap.ker F = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      ext j
      exact Fintype.linearIndependent_iff.mp hf c hc j
    obtain ⟨L, hL_comp⟩ := F.exists_leftInverse_of_injective hF_ker
    have hL : ∀ j : Fin n, L (f j) = Pi.single j 1 := fun j => by
      have hFj : F (Pi.single j 1) = f j := by
        change ∑ a : Fin n, (Pi.single j (1 : ℚ) : Fin n → ℚ) a • f a = f j
        rw [Finset.sum_eq_single j]
        · simp
        · intro a _ haj; simp [Pi.single_eq_of_ne haj]
        · intro h; exact (h (mem_univ j)).elim
      rw [← hFj]
      exact LinearMap.congr_fun hL_comp (Pi.single j 1)
    let LR : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun x k => ∑ i : Fin m, x i * (L (Pi.single i 1) k : ℝ)
        map_add' := fun x y => by ext k; simp [add_mul, sum_add_distrib]
        map_smul' := fun c x => by ext k; simp [mul_assoc, mul_sum] }
    have hLR : ∀ j : Fin n, LR (fun i => (f j i : ℝ)) = Pi.single j 1 := fun j => by
      ext k
      simp only [LR, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : L (f j) k = ∑ i : Fin m, f j i * L (Pi.single i 1) k := by
        have hdecomp : f j = ∑ i : Fin m, f j i • Pi.single i (1 : ℚ) := by
          ext a; simp [Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        simp [Finset.sum_apply, map_smul]
      have h2 := congrArg (fun a : ℚ => (a : ℝ)) (h1.symm.trans (congrFun (hL j) k))
      push_cast at h2
      rw [h2]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun x => LR x j) hc
    rw [map_sum, map_zero, Pi.zero_apply] at h0
    simp_rw [map_smul, hLR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h0
    rw [Finset.sum_eq_single j] at h0
    · simpa using h0
    · intro a _ haj; simp [haj.symm]
    · intro h; exact (h (mem_univ j)).elim
  -- Every `x ∈ Fin r → ℝ` is a sum `v_R + u_R` where `v_R ∈ span_ℝ (bV)` and `u_R ∈ span_ℝ (bU)`.
  let bV_R : Fin d → (Fin r → ℝ) := fun j i => ((bV j).1 i : ℝ)
  let bU_R : Fin dU → (Fin r → ℝ) := fun j i => ((bU j).1 i : ℝ)
  have hsum_dim : d + dU = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hVU
    rw [Module.finrank_pi, Fintype.card_fin] at h1; exact h1
  let combQ : Fin d ⊕ Fin dU → (Fin r → ℚ) := Sum.elim (fun j => (bV j).1) (fun j => (bU j).1)
  have hcombQ_li : LinearIndependent ℚ combQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ j : Fin d, c (Sum.inl j) • (bV j).1) +
        (∑ j : Fin dU, c (Sum.inr j) • (bU j).1) = 0 := by
      simpa [combQ, Fintype.sum_sum_type] using hc
    have hv_mem : (∑ j : Fin d, c (Sum.inl j) • (bV j).1) ∈ V :=
      Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ (bV j).2
    have hu_mem : (∑ j : Fin dU, c (Sum.inr j) • (bU j).1) ∈ U :=
      Submodule.sum_mem U fun j _ => Submodule.smul_mem U _ (bU j).2
    have hv_eq : (∑ j : Fin d, c (Sum.inl j) • (bV j).1) = -(∑ j : Fin dU, c (Sum.inr j) • (bU j).1) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hv0 : (∑ j : Fin d, c (Sum.inl j) • (bV j).1) = 0 := by
      have hinf : (∑ j : Fin d, c (Sum.inl j) • (bV j).1) ∈ V ⊓ U :=
        ⟨hv_mem, hv_eq ▸ U.neg_mem hu_mem⟩
      rw [hVU.inf_eq_bot] at hinf; exact hinf
    have hu0 : (∑ j : Fin dU, c (Sum.inr j) • (bU j).1) = 0 := by rw [hv0, zero_add] at hsplit; exact hsplit
    rintro (j | j)
    · have : ∑ a : Fin d, c (Sum.inl a) • bV a = 0 := Subtype.ext (by simpa using hv0)
      exact Fintype.linearIndependent_iff.mp bV.linearIndependent (fun a => c (Sum.inl a)) this j
    · have : ∑ a : Fin dU, c (Sum.inr a) • bU a = 0 := Subtype.ext (by simpa using hu0)
      exact Fintype.linearIndependent_iff.mp bU.linearIndependent (fun a => c (Sum.inr a)) this j
  let eSum : Fin d ⊕ Fin dU ≃ Fin r :=
    (Fintype.equivFinOfCardEq (by simp [hsum_dim]))
  have hcombR_li : LinearIndependent ℝ (fun k i => (combQ (eSum.symm k) i : ℝ)) :=
    hcast_inj (fun k => combQ (eSum.symm k)) (hcombQ_li.comp eSum.symm eSum.symm.injective)
  have hcombR_top : ⊤ ≤ Submodule.span ℝ (Set.range (fun k : Fin r => fun i : Fin r => (combQ (eSum.symm k) i : ℝ))) := by
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun k : Fin r => fun i : Fin r => (combQ (eSum.symm k) i : ℝ)))) =
        Module.finrank ℝ (Fin r → ℝ) := by
      rw [finrank_span_eq_card hcombR_li, Module.finrank_pi, Fintype.card_fin]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  let bR : Module.Basis (Fin r) ℝ (Fin r → ℝ) := Module.Basis.mk hcombR_li hcombR_top
  -- Also `φR` is injective on `span_ℝ bU_R`, because `φQ ∘ bU` is `ℚ`-linearly independent!
  have hφU_li : LinearIndependent ℚ (fun j : Fin dU => φQ (bU j).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hker : (∑ a : Fin dU, c a • (bU a).1) ∈ V := by
      change φQ _ = 0; rw [map_sum]; simp_rw [map_smul]; exact hc
    have hmemU : (∑ a : Fin dU, c a • (bU a).1) ∈ U :=
      Submodule.sum_mem U fun a _ => Submodule.smul_mem U _ (bU a).2
    have h0 : (∑ a : Fin dU, c a • (bU a).1) = 0 := by
      have hinf : (∑ a : Fin dU, c a • (bU a).1) ∈ V ⊓ U := ⟨hker, hmemU⟩
      rw [hVU.inf_eq_bot] at hinf; exact hinf
    have h0' : ∑ a : Fin dU, c a • bU a = 0 := Subtype.ext (by simpa using h0)
    exact Fintype.linearIndependent_iff.mp bU.linearIndependent c h0' j
  have hφUR_li : LinearIndependent ℝ (fun j : Fin dU => φR (bU_R j)) := by
    let eE := Fintype.equivFin E
    have hliE : LinearIndependent ℚ (fun j : Fin dU => fun a : Fin (Fintype.card E) => φQ (bU j).1 (eE.symm a)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      apply Fintype.linearIndependent_iff.mp hφU_li c _ j
      ext e
      have h1 := congrFun hc (eE e)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Equiv.symm_apply_apply] at h1 ⊢
      exact h1
    have hliR := hcast_inj _ hliE
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    apply Fintype.linearIndependent_iff.mp hliR c _ j
    ext a
    have h1 := congrFun hc (eE.symm a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    convert h1 using 2 with k
    congr 1
    simp only [φR, φQ, bU_R, LinearMap.coe_mk, AddHom.coe_mk, dotW]
    push_cast; rfl
  -- Decompose `w` in the `ℝ`-basis `bR`; its `U`-coordinates must all vanish since `w ∈ W = ker φR`!
  let coords : Fin d ⊕ Fin dU → ℝ := fun z => bR.repr w (eSum z)
  have hw_decomp : w = (∑ j : Fin d, coords (Sum.inl j) • bV_R j) +
      (∑ j : Fin dU, coords (Sum.inr j) • bU_R j) := by
    have h1 := (bR.sum_repr w).symm
    have h2 : ∑ k : Fin r, bR.repr w k • bR k =
        ∑ z : Fin d ⊕ Fin dU, coords z • (fun i => (combQ z i : ℝ)) := by
      refine Fintype.sum_equiv eSum.symm _ _ fun k => ?_
      simp [coords, bR, Equiv.apply_symm_apply]
    rw [h2, Fintype.sum_sum_type] at h1
    exact h1
  have hφV_zero : ∀ j : Fin d, φR (bV_R j) = 0 := fun j => by
    ext e
    have h0 : φQ (bV j).1 e = 0 := congrFun (bV j).2 e
    change dotW (bV_R j) e.1 = 0
    have hq := congrArg (fun a : ℚ => (a : ℝ)) h0
    simp only [φQ, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, Rat.cast_zero] at hq
    exact hq
  have hu_zero : ∀ j : Fin dU, coords (Sum.inr j) = 0 := by
    have hφw : φR w = 0 := hwW
    rw [hw_decomp, map_add, map_sum, map_sum] at hφw
    simp_rw [map_smul, hφV_zero, smul_zero, sum_const_zero, zero_add] at hφw
    exact Fintype.linearIndependent_iff.mp hφUR_li (fun j => coords (Sum.inr j)) hφw
  have hw_V : w = ∑ j : Fin d, coords (Sum.inl j) • bV_R j := by
    rw [hw_decomp]
    simp [hu_zero]
  -- Approximate `coords ∘ Sum.inl : Fin d → ℝ` by `cQ : Fin d → ℚ` to preserve `dotW _ g > 0` for `g ∈ G`!
  let evalV : (Fin d → ℝ) → (Fin r → ℝ) := fun t => ∑ j : Fin d, t j • bV_R j
  have hevalV_cont : Continuous evalV := by
    unfold evalV
    fun_prop
  have hopen : IsOpen { t : Fin d → ℝ | ∀ g ∈ G, 0 < dotW (evalV t) g } := by
    have heq : { t : Fin d → ℝ | ∀ g ∈ G, 0 < dotW (evalV t) g } =
        ⋂ g ∈ G, { t : Fin d → ℝ | 0 < dotW (evalV t) g } := by ext t; simp
    rw [heq]
    exact isOpen_biInter_finset fun g _ =>
      isOpen_lt continuous_const ((dotW_continuous g).comp hevalV_cont)
  have ht0_mem : (fun j => coords (Sum.inl j)) ∈ { t : Fin d → ℝ | ∀ g ∈ G, 0 < dotW (evalV t) g } := by
    intro g hg; change 0 < dotW (∑ j, coords (Sum.inl j) • bV_R j) g; rw [← hw_V]; exact hG g hg
  obtain ⟨cQ, hcQ⟩ := (denseRange_ratPi d).exists_mem_open hopen ⟨_, ht0_mem⟩
  let q : Fin r → ℚ := ∑ j : Fin d, cQ j • (bV j).1
  have hq_eq : (fun i => (q i : ℝ)) = evalV (fun j => (cQ j : ℝ)) := by
    ext i
    simp [q, evalV, bV_R, Finset.sum_apply]
  refine ⟨q, fun e he => ?_, fun g hg => ?_⟩
  · have hqV : q ∈ V := Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ (bV j).2
    have h0 : φQ q ⟨e, he⟩ = 0 := congrFun hqV ⟨e, he⟩
    have hR := congrArg (fun a : ℚ => (a : ℝ)) h0
    simp only [φQ, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_zero] at hR
    exact hR
  · rw [hq_eq]; exact hcQ g hg

/-- Draft 27 Lemma `le:geo`:
Given `P : Laurent (Index r)` with `r ≥ 2`, `P ≠ 0`, `IsRelPrime P (invert P)`,
`logMeasure P < Real.log 2`, and `newtonDim P ≥ 1`, either:
1. (Alternative 1) There exist a primitive integral weight `w : Fin r → ℤ`, `ε ∈ {1, -1}`, `v : Index r`
   such that `IsMatchedAt P (fun i => (w i : ℝ)) ε v` and
   `facePoly w (P - single v ε * invert P)` is NOT of the form `single n c * facePoly w P`.
2. (Alternative 2) There exist a primitive integral weight `w : Fin r → ℤ`, `ε ∈ {1, -1}`,
   `v : Index r`, and a nonzero `n₀ : Index r` with `dotW w n₀ = 0`, such that
   `minWeight w P = minWeight w (single v ε * invert P)`,
   `facePoly w P ≠ facePoly w (single v ε * invert P)`, and for EVERY `u : Fin r → ℝ` with
   `dotW u n₀ ≠ 0`, `facePoly u (facePoly w P) = facePoly u (facePoly w (single v ε * invert P))`. -/
theorem lemma_geo {r : ℕ} (hr : 2 ≤ r) {P : Laurent (Index r)}
    (hP : P ≠ 0) (hcop : IsRelPrime P (FirstLimit.Sparse.invert P))
    (hdim : 1 ≤ newtonDim P) (hlog : logMeasure P < Real.log 2) :
    (∃ (w : Fin r → ℤ) (ε : ℤ) (v : Index r),
      IsPrimitiveWeight w ∧ IsMatchedAt P (fun i => (w i : ℝ)) ε v ∧
      ¬ ∃ (c : ℤ) (n : Index r),
        facePoly (fun i => (w i : ℝ)) (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) =
          AddMonoidAlgebra.single n c * facePoly (fun i => (w i : ℝ)) P) ∨
    (∃ (w : Fin r → ℤ) (ε : ℤ) (v n₀ : Index r),
      IsPrimitiveWeight w ∧ (ε = 1 ∨ ε = -1) ∧ n₀ ≠ 0 ∧
      dotW (fun i => (w i : ℝ)) n₀ = 0 ∧
      minWeight (fun i => (w i : ℝ)) P =
        minWeight (fun i => (w i : ℝ)) (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) ∧
      facePoly (fun i => (w i : ℝ)) P ≠
        facePoly (fun i => (w i : ℝ)) (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) ∧
      ∀ u : Fin r → ℝ, dotW u n₀ ≠ 0 →
        facePoly u (facePoly (fun i => (w i : ℝ)) P) =
          facePoly u (facePoly (fun i => (w i : ℝ))
            (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P))) := by
  classical
  by_cases hAlt1 : ∃ (w : Fin r → ℤ) (ε : ℤ) (v : Index r),
      IsPrimitiveWeight w ∧ IsMatchedAt P (fun i => (w i : ℝ)) ε v ∧
      ¬ ∃ (c : ℤ) (n : Index r),
        facePoly (fun i => (w i : ℝ)) (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) =
          AddMonoidAlgebra.single n c * facePoly (fun i => (w i : ℝ)) P
  · exact Or.inl hAlt1
  right
  push Not at hAlt1
  have hinv_ne : FirstLimit.Sparse.invert P ≠ 0 := fun h0 => by
    have := congrArg FirstLimit.Sparse.invert h0
    rw [invert_involutive, map_zero] at this; exact hP this
  -- Helper: `P - L P^* ≠ 0` whenever `ε = ±1`.
  have hdiff_ne : ∀ (ε : ℤ) (v : Index r), (ε = 1 ∨ ε = -1) →
      P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P ≠ 0 := by
    intro ε v hε h0
    have hPL := sub_eq_zero.mp h0
    have hdvd : P ∣ FirstLimit.Sparse.invert P := by
      refine ⟨AddMonoidAlgebra.single (-v) ε, ?_⟩
      change FirstLimit.Sparse.invert P = P * AddMonoidAlgebra.single (-v) ε
      conv_rhs => rw [hPL]
      calc FirstLimit.Sparse.invert P
          = FirstLimit.Sparse.invert P * (AddMonoidAlgebra.single v ε * AddMonoidAlgebra.single (-v) ε) := by
            rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel,
              show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num,
              show (AddMonoidAlgebra.single (0 : Index r) (1 : ℤ) : Laurent (Index r)) = 1 from rfl,
              mul_one]
        _ = (AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) * AddMonoidAlgebra.single (-v) ε := by ring
    have h0dim := newtonDim_eq_zero_of_isUnit (hcop dvd_rfl hdvd)
    omega
  -- Step 1: Failure of Alternative 1 lifts from primitive integral weights to ALL matched real weights.
  have hReal_mon : ∀ (w : Fin r → ℝ) (ε : ℤ) (v : Index r), IsMatchedAt P w ε v →
      ∃ (c : ℤ) (n : Index r), c ≠ 0 ∧ 0 < dotW w n ∧
        facePoly w (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) =
          AddMonoidAlgebra.single n c * facePoly w P := by
    intro w ε v hm
    let L := AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P
    let Q := P - L
    have hQ_ne : Q ≠ 0 := hdiff_ne ε v hm.1
    obtain ⟨uP, huP_supp, huP_min⟩ := exists_mem_minWeight w hP
    obtain ⟨uQ, huQ_supp, huQ_min⟩ := exists_mem_minWeight w hQ_ne
    have hL_ne : L ≠ 0 := by
      intro h0
      have hF := facePoly_ne_zero w hP
      have hL0 : AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P = 0 := h0
      rw [hm.2, hL0] at hF
      exact hF (by ext x; simp [facePoly_coeff])
    obtain ⟨uL, huL_supp, huL_min⟩ := exists_mem_minWeight w hL_ne
    -- Finite equations and strict inequalities fixing `facePoly w P`, `facePoly w L`, `facePoly w Q`.
    let EP := (facePoly w P).coeff.support.image (fun x => x - uP)
    let EL := (facePoly w L).coeff.support.image (fun x => x - uL)
    let EQ := (facePoly w Q).coeff.support.image (fun x => x - uQ)
    let E0 : Finset (Index r) := {uP - uL}
    let E := EP ∪ EL ∪ EQ ∪ E0
    let GP := (P.coeff.support.filter (fun x => dotW w x ≠ minWeight w P)).image (fun x => x - uP)
    let G_L := (L.coeff.support.filter (fun x => dotW w x ≠ minWeight w L)).image (fun x => x - uL)
    let GQ := (Q.coeff.support.filter (fun x => dotW w x ≠ minWeight w Q)).image (fun x => x - uQ)
    let G0 : Finset (Index r) := {uQ - uP}
    let G := GP ∪ G_L ∪ GQ ∪ G0
    have hE : ∀ e ∈ E, dotW w e = 0 := by
      intro e he
      simp only [E, EP, EL, EQ, E0, mem_union, mem_image, mem_singleton] at he
      rcases he with (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
      · rw [facePoly_support, mem_filter] at hx; rw [dotW_sub, hx.2, huP_min, sub_self]
      · rw [facePoly_support, mem_filter] at hx; rw [dotW_sub, hx.2, huL_min, sub_self]
      · rw [facePoly_support, mem_filter] at hx; rw [dotW_sub, hx.2, huQ_min, sub_self]
      · rw [dotW_sub, huP_min, huL_min, minWeight_eq_of_isMatchedAt hP hm, sub_self]
    have hG : ∀ g ∈ G, 0 < dotW w g := by
      intro g hg
      simp only [G, GP, G_L, GQ, G0, mem_union, mem_image, mem_filter, mem_singleton] at hg
      rcases hg with (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
      · rw [dotW_sub, huP_min]; linarith [lt_of_le_of_ne (minWeight_le w hx.1) (Ne.symm hx.2)]
      · rw [dotW_sub, huL_min]; linarith [lt_of_le_of_ne (minWeight_le w hx.1) (Ne.symm hx.2)]
      · rw [dotW_sub, huQ_min]; linarith [lt_of_le_of_ne (minWeight_le w hx.1) (Ne.symm hx.2)]
      · rw [dotW_sub, huQ_min, huP_min]
        have hj := jumpFn_pos_of_isMatchedAt hP hcop hdim hm
        rw [jumpFn_eq_of_isMatchedAt hP hm] at hj
        exact hj
    obtain ⟨q, hqE, hqG⟩ := exists_rat_solution_of_real E G hE hG
    -- Clear denominators of `q` to get a nonzero integral weight `wZ`, then make it primitive `w'`.
    let D : ℕ := ∏ i : Fin r, (q i).den
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ => (q i).pos
    let wZ : Fin r → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hwZ_eq : ∀ i, (wZ i : ℝ) = (D : ℝ) * (q i : ℝ) := fun i => by
      dsimp only [wZ]
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
      have hmul : ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := by
        exact_mod_cast (Rat.num_div_den (q i)).symm
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
      push_cast; rw [hrat]; field_simp [hden_ne]
      calc ((q i).num : ℝ) * ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ)
          = ((q i).num : ℝ) * (((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ)) := by ring
        _ = ((q i).num : ℝ) * (D : ℝ) := by rw [hmul]
    have hwZ_ne : wZ ≠ 0 := by
      intro h0
      have hpos := hqG (uQ - uP) (by simp [G, G0])
      have hdot0 : (D : ℝ) * dotW (fun i => (q i : ℝ)) (uQ - uP) = 0 := by
        have : dotW (fun i => (wZ i : ℝ)) (uQ - uP) = 0 := by simp [dotW, h0]
        rw [← this]
        simp only [dotW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← hwZ_eq i]
      nlinarith
    obtain ⟨d, w', hd_pos, hprim, hw'_eq⟩ := make_primitive hwZ_ne
    have hscale : ∀ x : Index r,
        dotW (fun i => (w' i : ℝ)) x = ((D : ℝ) / (d : ℝ)) * dotW (fun i => (q i : ℝ)) x := fun x => by
      have hd_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
      simp only [dotW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (w' i : ℝ) = (D : ℝ) / (d : ℝ) * (q i : ℝ) := by
        have h1 : (wZ i : ℝ) = (d : ℝ) * (w' i : ℝ) := by exact_mod_cast hw'_eq i
        rw [hwZ_eq i] at h1
        field_simp [hd_ne]; linarith
      rw [hi]; ring
    have hpos_scale : 0 < (D : ℝ) / (d : ℝ) := div_pos hD_pos (Int.cast_pos.mpr hd_pos)
    let w'R : Fin r → ℝ := fun i => (w' i : ℝ)
    -- Show `facePoly w'R P = facePoly w P`, `facePoly w'R L = facePoly w L`, `facePoly w'R Q = facePoly w Q`.
    have hsame_face : ∀ (R : Laurent (Index r)) (uR : Index r),
        uR ∈ R.coeff.support → dotW w uR = minWeight w R →
        (∀ x ∈ (facePoly w R).coeff.support, dotW w'R (x - uR) = 0) →
        (∀ x ∈ R.coeff.support, dotW w x ≠ minWeight w R → 0 < dotW w'R (x - uR)) →
        facePoly w'R R = facePoly w R := by
      intro R uR huR_supp huR_min hEq hGt
      have hR_ne : R ≠ 0 := fun h0 => by rw [h0] at huR_supp; simp at huR_supp
      have hmin' : minWeight w'R R = dotW w'R uR := by
        apply le_antisymm (minWeight_le w'R huR_supp)
        obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight w'R hR_ne
        rw [← hxm]
        by_cases hface : dotW w x = minWeight w R
        · have hxF : x ∈ (facePoly w R).coeff.support := by
            rw [facePoly_support, mem_filter]; exact ⟨hx, hface⟩
          have := hEq x hxF; rw [dotW_sub] at this; linarith
        · have := hGt x hx hface; rw [dotW_sub] at this; linarith
      ext x
      rw [facePoly_coeff, facePoly_coeff, hmin']
      by_cases hx : x ∈ R.coeff.support
      · by_cases hface : dotW w x = minWeight w R
        · have hxF : x ∈ (facePoly w R).coeff.support := by
            rw [facePoly_support, mem_filter]; exact ⟨hx, hface⟩
          have h0 := hEq x hxF; rw [dotW_sub] at h0
          rw [ite_eq_left_iff.mpr fun hc => absurd (sub_eq_zero.mp h0) hc,
            ite_eq_left_iff.mpr fun hc => absurd hface hc]
        · have hpos := hGt x hx hface; rw [dotW_sub] at hpos
          rw [ite_eq_right_iff.mpr fun hc => absurd hc (ne_of_gt (sub_pos.mp hpos)),
            ite_eq_right_iff.mpr fun hc => absurd hc hface]
      · rw [Finsupp.notMem_support_iff.mp hx, ite_self, ite_self]
    have hFP : facePoly w'R P = facePoly w P :=
      hsame_face P uP huP_supp huP_min
        (fun x hx => by
          have hmem : x - uP ∈ E :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, hx, rfl⟩)))
          rw [show dotW w'R (x - uP) = _ from hscale _, hqE _ hmem, mul_zero])
        (fun x hx hne => by
          have hmem : x - uP ∈ G :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hne⟩, rfl⟩)))
          rw [show dotW w'R (x - uP) = _ from hscale _]
          exact mul_pos hpos_scale (hqG _ hmem))
    have hFL : facePoly w'R L = facePoly w L :=
      hsame_face L uL huL_supp huL_min
        (fun x hx => by
          have hmem : x - uL ∈ E :=
            mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩)))
          rw [show dotW w'R (x - uL) = _ from hscale _, hqE _ hmem, mul_zero])
        (fun x hx hne => by
          have hmem : x - uL ∈ G :=
            mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hne⟩, rfl⟩)))
          rw [show dotW w'R (x - uL) = _ from hscale _]
          exact mul_pos hpos_scale (hqG _ hmem))
    have hFQ : facePoly w'R Q = facePoly w Q :=
      hsame_face Q uQ huQ_supp huQ_min
        (fun x hx => by
          have hmem : x - uQ ∈ E :=
            mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩))
          rw [show dotW w'R (x - uQ) = _ from hscale _, hqE _ hmem, mul_zero])
        (fun x hx hne => by
          have hmem : x - uQ ∈ G :=
            mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hne⟩, rfl⟩))
          rw [show dotW w'R (x - uQ) = _ from hscale _]
          exact mul_pos hpos_scale (hqG _ hmem))
    have hm' : IsMatchedAt P w'R ε v := ⟨hm.1, by rw [hFP, hFL]; exact hm.2⟩
    obtain ⟨c, n, hcn⟩ := hAlt1 w' ε v hprim hm'
    rw [hFQ, hFP] at hcn
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, AddMonoidAlgebra.single_zero, zero_mul] at hcn
      exact facePoly_ne_zero w hQ_ne hcn
    have hwn_pos : 0 < dotW w n := by
      have hQ_min : minWeight w (facePoly w Q) = minWeight w Q := by
        apply le_antisymm
        · obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight w hQ_ne
          rw [← hxm]; exact minWeight_le w (by rw [facePoly_support, mem_filter]; exact ⟨hx, hxm⟩)
        · obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight w (facePoly_ne_zero w hQ_ne)
          rw [facePoly_support, mem_filter] at hx; linarith
      have hP_min : minWeight w (facePoly w P) = minWeight w P := by
        apply le_antisymm
        · obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight w hP
          rw [← hxm]; exact minWeight_le w (by rw [facePoly_support, mem_filter]; exact ⟨hx, hxm⟩)
        · obtain ⟨x, hx, hxm⟩ := exists_mem_minWeight w (facePoly_ne_zero w hP)
          rw [facePoly_support, mem_filter] at hx; linarith
      have hmin_eq : minWeight w Q = dotW w n + minWeight w P := by
        rw [← hQ_min, hcn, minWeight_single_mul w hc_ne n (facePoly_ne_zero w hP), hP_min]
      have hj := jumpFn_pos_of_isMatchedAt hP hcop hdim hm
      rw [jumpFn_eq_of_isMatchedAt hP hm] at hj
      linarith
    exact ⟨c, n, hc_ne, hwn_pos, hcn⟩
  -- Step 2: Pick a generic matched weight `w₀`.
  let diffs : Finset (Index r) :=
    ((P.coeff.support ×ˢ P.coeff.support).image (fun p => p.1 - p.2)).filter (· ≠ 0)
  obtain ⟨w₀, hw₀⟩ := exists_avoiding_hyperplanes diffs (fun v hv => (mem_filter.mp hv).2)
  have hgen_matched : IsMatched P w₀ := by
    obtain ⟨u₁, hu₁, hmin₁⟩ := exists_mem_minWeight w₀ hP
    obtain ⟨u₂, hu₂, hmin₂⟩ := exists_mem_minWeight (-w₀) hP
    have huniq₁ : ∀ u ∈ P.coeff.support, u ≠ u₁ → dotW w₀ u₁ < dotW w₀ u := fun u hu hne => by
      refine lt_of_le_of_ne (by rw [hmin₁]; exact minWeight_le w₀ hu) ?_
      intro heq
      have hmem : u - u₁ ∈ diffs := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(u, u₁), mem_product.mpr ⟨hu, hu₁⟩, rfl⟩,
          sub_ne_zero.mpr hne⟩
      exact hw₀ _ hmem (by rw [dotW_sub]; linarith)
    have huniq₂ : ∀ u ∈ P.coeff.support, u ≠ u₂ → dotW (-w₀) u₂ < dotW (-w₀) u := fun u hu hne => by
      refine lt_of_le_of_ne (by rw [hmin₂]; exact minWeight_le (-w₀) hu) ?_
      intro heq
      have hmem : u - u₂ ∈ diffs := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(u, u₂), mem_product.mpr ⟨hu, hu₂⟩, rfl⟩,
          sub_ne_zero.mpr hne⟩
      have h0 : dotW (-w₀) (u - u₂) = 0 := by rw [dotW_sub]; linarith
      rw [dotW_neg_left, neg_eq_zero] at h0
      exact hw₀ _ hmem h0
    have hc₁ := vertex_coeff_pm_one hP hlog hu₁ huniq₁
    have hc₂ := vertex_coeff_pm_one hP hlog hu₂ huniq₂
    let ε₀ : ℤ := P.coeff u₁ * P.coeff u₂
    have hε₀ : ε₀ = 1 ∨ ε₀ = -1 := by rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2 <;> simp [ε₀, h1, h2]
    have hface₁ : facePoly w₀ P = AddMonoidAlgebra.single u₁ (P.coeff u₁) := by
      ext u
      rw [facePoly_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : u = u₁
      · subst h; rw [ite_eq_left_iff.mpr fun hc => absurd hmin₁ hc, ite_eq_left rfl]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
        by_cases hu : u ∈ P.coeff.support
        · rw [ite_eq_right_iff.mpr fun hc => absurd hc (ne_of_gt (by rw [← hmin₁]; exact huniq₁ u hu h))]
        · rw [Finsupp.notMem_support_iff.mp hu, ite_self]
    have hface₂ : facePoly (-w₀) P = AddMonoidAlgebra.single u₂ (P.coeff u₂) := by
      ext u
      rw [facePoly_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : u = u₂
      · subst h; rw [ite_eq_left_iff.mpr fun hc => absurd hmin₂ hc, ite_eq_left rfl]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
        by_cases hu : u ∈ P.coeff.support
        · rw [ite_eq_right_iff.mpr fun hc => absurd hc (ne_of_gt (by rw [← hmin₂]; exact huniq₂ u hu h))]
        · rw [Finsupp.notMem_support_iff.mp hu, ite_self]
    refine ⟨ε₀, u₁ + u₂, hε₀, ?_⟩
    have hε₀_ne : ε₀ ≠ 0 := by rcases hε₀ with h | h <;> omega
    rw [facePoly_single_mul w₀ hε₀_ne (u₁ + u₂) hinv_ne, facePoly_invert w₀ hP,
      hface₁, hface₂, invert_single, AddMonoidAlgebra.single_mul_single]
    congr 1
    · abel
    · dsimp only [ε₀]; rcases hc₂ with h2 | h2 <;> rw [h2] <;> ring
  obtain ⟨ε₀, v₀, hm₀⟩ := hgen_matched
  obtain ⟨c₀, n₀, hc₀_ne, hwn₀_pos, hface₀⟩ := hReal_mon w₀ ε₀ v₀ hm₀
  have hn₀_ne : n₀ ≠ 0 := fun h0 => by rw [h0, dotW_zero] at hwn₀_pos; exact lt_irrefl _ hwn₀_pos
  -- Step 3: Local constancy of `(ε, v, n)` near any matched `w`, and clopen argument on open half-space `H_+ = {w | dotW w n₀ > 0}`.
  have hlocal_const : ∀ (w : Fin r → ℝ) (ε : ℤ) (v : Index r), IsMatchedAt P w ε v →
      ∀ (c : ℤ) (n : Index r), c ≠ 0 →
      facePoly w (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) =
        AddMonoidAlgebra.single n c * facePoly w P →
      ∀ᶠ w' in 𝓝 w, IsMatchedAt P w' ε v ∧
        facePoly w' (P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P) =
          AddMonoidAlgebra.single n c * facePoly w' P ∧
        jumpFn P w' = dotW w' n := by
    intro w ε v hm c n hc_ne hcn
    let Q := P - AddMonoidAlgebra.single v ε * FirstLimit.Sparse.invert P
    have hQ_ne : Q ≠ 0 := hdiff_ne ε v hm.1
    filter_upwards [isMatchedAt_nhds hP hm, facePoly_refine_nhds w hP,
      facePoly_refine_nhds w hQ_ne] with w' hm' hP' hQ'
    refine ⟨hm', ?_, ?_⟩
    · rw [hQ'.1, hcn, facePoly_single_mul w' hc_ne n (facePoly_ne_zero w hP), ← hP'.1]
    · rw [jumpFn_eq_of_isMatchedAt hP hm', hQ'.2, hcn,
        minWeight_single_mul w' hc_ne n (facePoly_ne_zero w hP), ← hP'.2]
      ring
  let L₀ := AddMonoidAlgebra.single v₀ ε₀ * FirstLimit.Sparse.invert P
  let Q₀ := P - L₀
  have hL₀_ne : L₀ ≠ 0 := by
    intro h0
    have hF := facePoly_ne_zero w₀ hP
    rw [hm₀.2, show AddMonoidAlgebra.single v₀ ε₀ * FirstLimit.Sparse.invert P = L₀ from rfl, h0] at hF
    exact hF (by ext x; simp [facePoly_coeff])
  let Hpos : Set (Fin r → ℝ) := { w | 0 < dotW w n₀ }
  let S : Set (Fin r → ℝ) :=
    { w ∈ Hpos | IsMatchedAt P w ε₀ v₀ ∧
      ∃ c : ℤ, c ≠ 0 ∧ facePoly w Q₀ = AddMonoidAlgebra.single n₀ c * facePoly w P }
  have hHpos_open : IsOpen Hpos := isOpen_lt continuous_const (dotW_continuous n₀)
  have hHpos_conn : IsPreconnected Hpos := by
    have hconv : Convex ℝ Hpos := by
      intro x hx y hy a b ha hb hab
      change 0 < dotW (a • x + b • y) n₀
      have hlin : dotW (a • x + b • y) n₀ = a * dotW x n₀ + b * dotW y n₀ := by
        simp only [dotW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, Finset.mul_sum]
      rw [hlin]
      rcases lt_or_eq_of_le ha with ha' | rfl
      · have h1 : 0 < a * dotW x n₀ := mul_pos ha' hx
        have h2 : 0 ≤ b * dotW y n₀ := mul_nonneg hb (le_of_lt hy)
        linarith
      · have hb1 : b = 1 := by linarith
        have hy' : 0 < dotW y n₀ := hy
        rw [hb1]; simpa using hy'
    exact hconv.isPreconnected
  have hw₀_S : w₀ ∈ S := ⟨hwn₀_pos, hm₀, c₀, hc₀_ne, hface₀⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwH, hwm, c, hc_ne, hcn⟩
    filter_upwards [hHpos_open.mem_nhds hwH, hlocal_const w ε₀ v₀ hwm c n₀ hc_ne hcn] with
      w' hw'H ⟨hw'm, hw'f, _⟩
    exact ⟨hw'H, hw'm, c, hc_ne, hw'f⟩
  have hS_jump : ∀ w ∈ S, jumpFn P w = dotW w n₀ := by
    intro w ⟨_, hwm, c, hc_ne, hcn⟩
    exact ((hlocal_const w ε₀ v₀ hwm c n₀ hc_ne hcn).self_of_nhds).2.2
  have hS_closed_in : ∀ w ∈ Hpos, w ∈ closure S → w ∈ S := by
    intro w hwH hw_cl
    -- Continuity of `jumpFn P` gives `jumpFn P w = dotW w n₀ > 0`, hence `IsMatched P w`.
    have hjump_eq : jumpFn P w = dotW w n₀ := by
      have hcl_set : S ⊆ { x | jumpFn P x = dotW x n₀ } := fun x hx => hS_jump x hx
      have hclosed : IsClosed { x : Fin r → ℝ | jumpFn P x = dotW x n₀ } :=
        isClosed_eq (continuous_jumpFn hP hcop hdim) (dotW_continuous n₀)
      exact hclosed.closure_subset_iff.mpr hcl_set hw_cl
    have hjpos : 0 < jumpFn P w := hjump_eq.symm ▸ hwH
    have hm : IsMatched P w := by
      by_contra hnm
      simp only [jumpFn, dite_eq_right hnm] at hjpos
      exact lt_irrefl _ hjpos
    obtain ⟨ε, v, hwm⟩ := hm
    obtain ⟨c, n, hc_ne, _, hcn⟩ := hReal_mon w ε v hwm
    have hloc := hlocal_const w ε v hwm c n hc_ne hcn
    -- Since `w ∈ closure S`, pick `w' ∈ S` in the local neighborhood of `w`.
    obtain ⟨w', hw'_loc, hw'_S⟩ := mem_closure_iff_nhds.mp hw_cl _ hloc
    have huniq := isMatchedAt_unique hP hw'_loc.1 hw'_S.2.1
    obtain ⟨hε_eq, hv_eq⟩ := huniq
    subst hε_eq; subst hv_eq
    obtain ⟨c', hc'_ne, hcn'⟩ := hw'_S.2.2
    have hsingle_eq : AddMonoidAlgebra.single n c = (AddMonoidAlgebra.single n₀ c' : Laurent (Index r)) := by
      apply mul_right_cancel₀ (facePoly_ne_zero w' hP)
      exact hw'_loc.2.1.symm.trans hcn'
    have hn_eq : n = n₀ := by
      by_contra hne
      have hc := congrArg (fun R : Laurent (Index r) => R.coeff n) hsingle_eq
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_left rfl, ite_eq_right_iff.mpr fun h => absurd h hne] at hc
      exact hc_ne hc
    subst hn_eq
    exact ⟨hwH, hwm, c, hc_ne, hcn⟩
  have hHpos_sub_S : Hpos ⊆ S := by
    -- `Hpos ⊆ S ∪ (Hpos \ S)` with both open in `Hpos` (actually `Hpos \ closure S` is open and disjoint from `S`).
    have hsub : Hpos ⊆ S ∪ (closure S)ᶜ := by
      intro w hw
      by_cases hcl : w ∈ closure S
      · exact Or.inl (hS_closed_in w hw hcl)
      · exact Or.inr hcl
    have hdisj : Disjoint S (closure S)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr subset_closure
    have hnonempty : (Hpos ∩ S).Nonempty := ⟨w₀, hwn₀_pos, hw₀_S⟩
    have hnot_right : ¬ (Hpos ∩ (closure S)ᶜ).Nonempty := by
      intro hne2
      have hdisj_inter : (Hpos ∩ (S ∩ (closure S)ᶜ)).Nonempty :=
        hHpos_conn S (closure S)ᶜ hS_open isClosed_closure.isOpen_compl hsub hnonempty hne2
      obtain ⟨x, _, hxS, hxC⟩ := hdisj_inter
      exact hxC (subset_closure hxS)
    intro w hw
    rcases hsub hw with h | h
    · exact h
    · exact (hnot_right ⟨w, hw, h⟩).elim
  -- Step 4: Construct a primitive integral weight `w` on the hyperplane `dotW w n₀ = 0`.
  have hex_i₀ : ∃ i₀ : Fin r, ofLex n₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hn₀_ne
    apply ofLex.injective; ext i; exact hall i
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hex_i₁ : ∃ i₁ : Fin r, i₁ ≠ i₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin r) = i₀
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨i₁, hi₁⟩ := hex_i₁
  let wRaw : Fin r → ℤ := fun i =>
    if i = i₀ then ofLex n₀ i₁ else if i = i₁ then -ofLex n₀ i₀ else 0
  have hwRaw_ne : wRaw ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i₁
    simp [wRaw, hi₁] at h1
    exact hi₀ h1
  have hwRaw_orth : ∑ i : Fin r, wRaw i * ofLex n₀ i = 0 := by
    have hsum : ∀ i : Fin r, wRaw i * ofLex n₀ i =
        (if i = i₀ then ofLex n₀ i₁ * ofLex n₀ i₀ else 0) +
        (if i = i₁ then -ofLex n₀ i₀ * ofLex n₀ i₁ else 0) := fun i => by
      dsimp only [wRaw]
      by_cases h0 : i = i₀
      · subst h0; simp [hi₁.symm]
      · by_cases h1 : i = i₁
        · subst h1; simp [hi₁]
        · simp [h0, h1]
    simp_rw [hsum]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    ring
  obtain ⟨d, w, hd_pos, hprim, hw_eq⟩ := make_primitive hwRaw_ne
  let wR : Fin r → ℝ := fun i => (w i : ℝ)
  have hw_orth : dotW wR n₀ = 0 := by
    have hZ : ∑ i : Fin r, w i * ofLex n₀ i = 0 := by
      have hmul : d * (∑ i : Fin r, w i * ofLex n₀ i) = 0 := by
        rw [Finset.mul_sum]
        have : ∀ i, d * (w i * ofLex n₀ i) = wRaw i * ofLex n₀ i := fun i => by
          rw [hw_eq i]; ring
        simp_rw [this]; exact hwRaw_orth
      exact (mul_eq_zero.mp hmul).resolve_left hd_pos.ne'
    have hR : ((∑ i : Fin r, w i * ofLex n₀ i : ℤ) : ℝ) = 0 := by rw [hZ, Int.cast_zero]
    push_cast at hR
    exact hR
  -- Step 5: Verify all properties of Alternative 2 at `wR`.
  let n₀R : Fin r → ℝ := fun i => (ofLex n₀ i : ℝ)
  have hn₀R_pos : 0 < dotW n₀R n₀ := by
    unfold dotW n₀R
    refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, mem_univ i₀, ?_⟩
    exact mul_self_pos.mpr (Int.cast_ne_zero.mpr hi₀)
  have htend_pos : Tendsto (fun δ : ℝ => wR + δ • n₀R) (𝓝[>] 0) (𝓝 wR) := by
    have hcont : Continuous (fun δ : ℝ => wR + δ • n₀R) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h1
  have hin_Hpos : ∀ δ : ℝ, 0 < δ → wR + δ • n₀R ∈ Hpos := fun δ hδ => by
    change 0 < dotW (wR + δ • n₀R) n₀
    have hlin : dotW (wR + δ • n₀R) n₀ = dotW wR n₀ + δ * dotW n₀R n₀ := by
      simp only [dotW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, Finset.mul_sum]
    rw [hlin, hw_orth, zero_add]
    exact mul_pos hδ hn₀R_pos
  have hmin_eq : minWeight wR P = minWeight wR L₀ := by
    have h1 : Tendsto (fun δ : ℝ => minWeight (wR + δ • n₀R) P) (𝓝[>] 0) (𝓝 (minWeight wR P)) :=
      ((minWeight_continuous P).tendsto wR).comp htend_pos
    have h2 : Tendsto (fun δ : ℝ => minWeight (wR + δ • n₀R) L₀) (𝓝[>] 0) (𝓝 (minWeight wR L₀)) :=
      ((minWeight_continuous L₀).tendsto wR).comp htend_pos
    have hev : (fun δ : ℝ => minWeight (wR + δ • n₀R) P) =ᶠ[𝓝[>] 0]
        (fun δ : ℝ => minWeight (wR + δ • n₀R) L₀) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact minWeight_eq_of_isMatchedAt hP (hHpos_sub_S (hin_Hpos δ hδ)).2.1
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have hface_ne : facePoly wR P ≠ facePoly wR L₀ := by
    intro heq
    have hm : IsMatchedAt P wR ε₀ v₀ := ⟨hm₀.1, heq⟩
    have hjpos := jumpFn_pos_of_isMatchedAt hP hcop hdim hm
    have h1 : Tendsto (fun δ : ℝ => jumpFn P (wR + δ • n₀R)) (𝓝[>] 0) (𝓝 (jumpFn P wR)) :=
      ((continuous_jumpFn hP hcop hdim).tendsto wR).comp htend_pos
    have h2 : Tendsto (fun δ : ℝ => dotW (wR + δ • n₀R) n₀) (𝓝[>] 0) (𝓝 (dotW wR n₀)) :=
      ((dotW_continuous n₀).tendsto wR).comp htend_pos
    have hev : (fun δ : ℝ => jumpFn P (wR + δ • n₀R)) =ᶠ[𝓝[>] 0]
        (fun δ : ℝ => dotW (wR + δ • n₀R) n₀) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hS_jump _ (hHpos_sub_S (hin_Hpos δ hδ))
    have hj0 : jumpFn P wR = 0 := (tendsto_nhds_unique (h1.congr' hev) h2).trans hw_orth
    linarith
  have hface_pert : ∀ u : Fin r → ℝ, dotW u n₀ ≠ 0 →
      facePoly u (facePoly wR P) = facePoly u (facePoly wR L₀) := by
    intro u hu
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, facePoly (wR + δ • u) P = facePoly u (facePoly wR P) ∧
        facePoly (wR + δ • u) L₀ = facePoly u (facePoly wR L₀) ∧ 0 < δ := by
      filter_upwards [facePoly_add_small wR u hP, facePoly_add_small wR u hL₀_ne,
        self_mem_nhdsWithin] with δ h1 h2 hδ
      exact ⟨h1, h2, hδ⟩
    obtain ⟨δ, h1, h2, hδ⟩ := hev.exists
    rw [← h1, ← h2]
    have hdot : dotW (wR + δ • u) n₀ = δ * dotW u n₀ := by
      have hlin : dotW (wR + δ • u) n₀ = dotW wR n₀ + δ * dotW u n₀ := by
        simp only [dotW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, Finset.mul_sum]
      rw [hlin, hw_orth, zero_add]
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have hmem : -(wR + δ • u) ∈ Hpos := by
        change 0 < dotW (-(wR + δ • u)) n₀
        rw [dotW_neg_left, hdot]
        nlinarith
      have hm_neg := isMatchedAt_neg hP (hHpos_sub_S hmem).2.1
      rw [neg_neg] at hm_neg
      exact hm_neg.2
    · have hmem : wR + δ • u ∈ Hpos := by
        change 0 < dotW (wR + δ • u) n₀
        rw [hdot]; exact mul_pos hδ hpos
      exact (hHpos_sub_S hmem).2.1.2
  exact ⟨w, ε₀, v₀, n₀, hprim, hm₀.1, hn₀_ne, hw_orth, hmin_eq, hface_ne, hface_pert⟩

end FirstLimit
