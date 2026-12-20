module

public import Boyd.Differential.RationalFunctions

@[expose] public section

/-!
# Rosenlicht's logarithmic derivative argument
-/

noncomputable section

namespace Manuscript.D26

open Polynomial MvPolynomial PowerSeries Filter Finset BigOperators
open scoped Matrix IntermediateField

section Rosenlicht

/-- Existence of integral projection weights preserving zero-sums of `ℤ`-linear combinations. -/
lemma exists_int_weights_of_lin {C : Type*} [Field C] [CharZero C]
    {m : ℕ} (c : Fin m → C) (j₀ : Fin m) (hc₀ : c j₀ = 1) :
    ∃ v : Fin m → ℤ, v j₀ ≠ 0 ∧ ∀ z : Fin m → ℤ,
      (∑ j : Fin m, c j * (z j : C) = 0) → ∑ j : Fin m, v j * z j = 0 := by
  let L : Submodule ℚ (Fin m → ℚ) :=
    Submodule.span ℚ { w : Fin m → ℚ | ∃ z : Fin m → ℤ,
      (∑ j : Fin m, c j * (z j : C) = 0) ∧ w = fun j => (z j : ℚ) }
  let e₀ : Fin m → ℚ := Pi.single j₀ (1 : ℚ)
  have he₀_notMem : e₀ ∉ L := by
    intro hmem
    let φ : (Fin m → ℚ) →ₗ[ℚ] C :=
      { toFun := fun w => ∑ j : Fin m, c j * ((w j : ℚ) : C)
        map_add' := fun x y => by
          simp only [Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun q x => by
          simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply]
          rw [Rat.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hL_ker : L ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨z, hz, rfl⟩
      change (∑ j : Fin m, c j * ((z j : ℚ) : C)) = 0
      simpa only [Rat.cast_intCast] using hz
    have h0 := hL_ker hmem
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, e₀, Pi.single_apply,
      apply_ite (fun q : ℚ => (q : C)), Rat.cast_one, Rat.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hc₀] at h0
    exact one_ne_zero h0
  let incl : ℚ →ₗ[ℚ] (Fin m → ℚ) := LinearMap.toSpanSingleton ℚ (Fin m → ℚ) e₀
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    have h := congrFun hab j₀
    simpa [incl, e₀] using h
  have hdisj : Disjoint (LinearMap.range incl) L := by
    rw [Submodule.disjoint_def]
    intro x hx_r hx_L
    obtain ⟨q, rfl⟩ := hx_r
    by_cases hq : q = 0
    · simp [hq]
    · exfalso; apply he₀_notMem
      have h1 : q⁻¹ • (incl q) ∈ L := Submodule.smul_mem L q⁻¹ hx_L
      have heq : q⁻¹ • (incl q) = e₀ := by
        rw [LinearMap.toSpanSingleton_apply, smul_smul, inv_mul_cancel₀ hq, one_smul]
      rwa [heq] at h1
  obtain ⟨W, hW⟩ := (LinearMap.range incl ⊔ L).exists_isCompl
  have hcompl : IsCompl (LinearMap.range incl) (L ⊔ W) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx_r hx_lw
      rw [Submodule.mem_sup] at hx_lw
      obtain ⟨l, hl, w, hw, hlw⟩ := hx_lw
      have hw_mem : w ∈ LinearMap.range incl ⊔ L := by
        have hw_eq : w = x - l := eq_sub_of_add_eq' hlw
        rw [hw_eq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hx_r) (Submodule.mem_sup_right hl)
      have hw0 : w = 0 := by
        have : w ∈ (LinearMap.range incl ⊔ L) ⊓ W := ⟨hw_mem, hw⟩
        rwa [hW.disjoint.eq_bot] at this
      have hx_eq : x = l := by rw [← hlw, hw0, add_zero]
      have hxL : x ∈ L := hx_eq ▸ hl
      exact Submodule.disjoint_def.mp hdisj x hx_r hxL
    · rw [codisjoint_iff, ← sup_assoc, hW.codisjoint.eq_top]
  let π : (Fin m → ℚ) →ₗ[ℚ] ℚ := LinearMap.linearProjOfIsCompl (L ⊔ W) incl hincl_inj hcompl
  have hπ₀ : π e₀ = 1 := by
    have he₀_eq : incl 1 = e₀ := by simp [incl]
    rw [← he₀_eq]
    exact LinearMap.linearProjOfIsCompl_apply_left (L ⊔ W) incl hincl_inj hcompl 1
  have hπ_L : ∀ w ∈ L, π w = 0 := fun w hw =>
    LinearMap.linearProjOfIsCompl_apply_right' (L ⊔ W) incl hincl_inj hcompl w (Submodule.mem_sup_left hw)
  let qvals : Fin m → ℚ := fun j => π (Pi.single j (1 : ℚ))
  let D : ℕ := ∏ j : Fin m, (qvals j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (qvals j).pos
  refine ⟨fun j => ((D : ℚ) * qvals j).num, ?_, ?_⟩
  · have hq0 : qvals j₀ = 1 := by simpa [qvals] using hπ₀
    simp only [hq0, mul_one, Rat.num_natCast]
    exact Int.natCast_ne_zero.mpr hD_pos.ne'
  · intro z hz
    have hD_int : ∀ j : Fin m, ((qvals j).den : ℤ) ∣ (D : ℤ) := fun j =>
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hexact : ∀ j : Fin m, ((((D : ℚ) * qvals j).num : ℤ) : ℚ) = (D : ℚ) * qvals j := fun j => by
      have hd_ne : ((qvals j).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (qvals j).pos.ne'
      obtain ⟨k, hk⟩ := hD_int j
      have hrat : (D : ℚ) * qvals j = ((k * (qvals j).num : ℤ) : ℚ) := by
        have hk'' : (D : ℚ) = (k : ℚ) * ((qvals j).den : ℚ) := by exact_mod_cast hk.trans (mul_comm _ _)
        have hdq : ((qvals j).den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
        calc (D : ℚ) * qvals j = (k : ℚ) * ((qvals j).den : ℚ) * (((qvals j).num : ℚ) / ((qvals j).den : ℚ)) := by
              rw [hk'', Rat.num_div_den (qvals j)]
          _ = ((k * (qvals j).num : ℤ) : ℚ) := by
              field_simp [hdq]; push_cast; ring
      rw [hrat, Rat.num_intCast]
    have hmem : (fun j => (z j : ℚ)) ∈ L := Submodule.subset_span ⟨z, hz, rfl⟩
    have hzeroQ : π (fun j => (z j : ℚ)) = 0 := hπ_L _ hmem
    have hdecomp : (fun j => (z j : ℚ)) = ∑ j : Fin m, (z j : ℚ) • Pi.single j (1 : ℚ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdecomp, map_sum] at hzeroQ
    simp only [map_smul, smul_eq_mul] at hzeroQ
    have hsumQ : ((∑ j : Fin m, (((D : ℚ) * qvals j).num * z j : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hexact]
      calc (∑ j : Fin m, (D : ℚ) * qvals j * (z j : ℚ))
          = (D : ℚ) * ∑ j : Fin m, (z j : ℚ) * qvals j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (D : ℚ) * 0 := by rw [hzeroQ]
        _ = 0 := mul_zero _
    exact Int.cast_injective hsumQ

def deriv_lift_intermediateField {C K : Type*} [Field C] [Field K] [Algebra C K]
    (K₀ : IntermediateField C K) (D : Derivation C K K) (hK₀ : ∀ e : K₀, D e.1 = 0) :
    Derivation K₀ K K where
  toFun := D
  map_add' := D.map_add
  map_smul' e x := by
    change D (e.1 * x) = e.1 * D x
    rw [D.leibniz, hK₀ e, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

lemma finiteDimensional_adjoin_finset {E₀ K : Type*} [Field E₀] [Field K] [Algebra E₀ K]
    (S : Finset K) (hS : ∀ s ∈ S, IsAlgebraic E₀ s) :
    FiniteDimensional E₀ ↥(IntermediateField.adjoin E₀ (S : Set K)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.coe_empty, IntermediateField.adjoin_empty]
    exact (IntermediateField.botEquiv (F := E₀) (E := K)).symm.toLinearEquiv.finiteDimensional
  | @insert a S₀ ha ih =>
    have hS₀ : ∀ s ∈ S₀, IsAlgebraic E₀ s := fun s hs => hS s (Finset.mem_insert_of_mem hs)
    have hFD₀ := ih hS₀
    let E₁ : IntermediateField E₀ K := IntermediateField.adjoin E₀ (S₀ : Set K)
    have ha_algE₀ : IsAlgebraic E₀ a := hS a (Finset.mem_insert_self a S₀)
    have ha_algE₁ : IsAlgebraic E₁ a := by
      rcases ha_algE₀ with ⟨p, hp0, hpa⟩
      refine ⟨p.map (algebraMap E₀ E₁), (Polynomial.map_ne_zero_iff
        (FaithfulSMul.algebraMap_injective E₀ E₁)).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpa
    let _ : FiniteDimensional E₁ ↥(E₁⟮a⟯) :=
      IntermediateField.adjoin.finiteDimensional ha_algE₁.isIntegral
    have hFD_top : FiniteDimensional E₀ ↥(E₁⟮a⟯) :=
      FiniteDimensional.trans E₀ E₁ ↥(E₁⟮a⟯)
    have heq_sub : (IntermediateField.adjoin E₀ (insert a (S₀ : Set K)) : Set K) =
        (E₁⟮a⟯ : Set K) := by
      let F_E₀ : IntermediateField E₀ K :=
        { carrier := (E₁⟮a⟯ : Set K)
          zero_mem' := (E₁⟮a⟯).zero_mem
          one_mem' := (E₁⟮a⟯).one_mem
          add_mem' := (E₁⟮a⟯).add_mem
          mul_mem' := (E₁⟮a⟯).mul_mem
          inv_mem' := fun _ hx => (E₁⟮a⟯).inv_mem hx
          algebraMap_mem' := fun x =>
            (E₁⟮a⟯).algebraMap_mem (algebraMap E₀ E₁ x) }
      have hle1 : IntermediateField.adjoin E₀ (insert a (S₀ : Set K)) ≤ F_E₀ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | hx)
        · subst x; exact IntermediateField.mem_adjoin_simple_self E₁ a
        · exact (E₁⟮a⟯).algebraMap_mem ⟨x, IntermediateField.subset_adjoin E₀ _ hx⟩
      have hE₁_le : E₁ ≤ IntermediateField.adjoin E₀ (insert a (S₀ : Set K)) :=
        IntermediateField.adjoin_le_iff.mpr ((Set.subset_insert a (S₀ : Set K)).trans (IntermediateField.subset_adjoin E₀ _))
      let F_E₁ : IntermediateField E₁ K :=
        { carrier := (IntermediateField.adjoin E₀ (insert a (S₀ : Set K)) : Set K)
          zero_mem' := (IntermediateField.adjoin E₀ (insert a (S₀ : Set K))).zero_mem
          one_mem' := (IntermediateField.adjoin E₀ (insert a (S₀ : Set K))).one_mem
          add_mem' := (IntermediateField.adjoin E₀ (insert a (S₀ : Set K))).add_mem
          mul_mem' := (IntermediateField.adjoin E₀ (insert a (S₀ : Set K))).mul_mem
          inv_mem' := fun _ hx => (IntermediateField.adjoin E₀ (insert a (S₀ : Set K))).inv_mem hx
          algebraMap_mem' := fun x => hE₁_le x.2 }
      have hle2 : E₁⟮a⟯ ≤ F_E₁ := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.subset_adjoin E₀ _ (Set.mem_insert a _)
      exact le_antisymm hle1 hle2
    let e : ↥(E₁⟮a⟯) ≃ₗ[E₀] ↥(IntermediateField.adjoin E₀ (insert a (S₀ : Set K))) :=
      { toFun := fun x => ⟨x.1, show x.1 ∈ (IntermediateField.adjoin E₀ (insert a (S₀ : Set K)) : Set K) by
          rw [heq_sub]; exact x.2⟩
        invFun := fun x => ⟨x.1, show x.1 ∈ (E₁⟮a⟯ : Set K) by
          rw [← heq_sub]; exact x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [Finset.coe_insert]
    exact e.finiteDimensional

/-- Any `R`-derivation into a `K`-module vanishes at every `R`-algebraic element of a char-zero field `K`. -/
lemma deriv_eq_zero_of_isAlgebraic_elem {R K M : Type*} [Field R] [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [Module R M] [Algebra R K] [IsScalarTower R K M]
    (δ : Derivation R K M) {z : K} (hz : IsAlgebraic R z) : δ z = 0 := by
  have hint : IsIntegral R z := hz.isIntegral
  let p : R[X] := minpoly R z
  have hp_irr : Irreducible p := minpoly.irreducible hint
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have : CharZero R := RingHom.charZero (algebraMap R K)
  have hp_sep : p.Separable := hp_irr.separable
  have hderiv_ne : Polynomial.aeval z p.derivative ≠ 0 := by
    intro h0
    have hdvd : p ∣ p.derivative := minpoly.dvd R z h0
    exact hp_irr.not_isUnit (hp_sep.isUnit_of_dvd' dvd_rfl hdvd)
  have h0 : Polynomial.aeval z p = 0 := minpoly.aeval R z
  have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), algebraMap R K (p.coeff i) * z ^ i) = 0 := by
    rw [← Polynomial.eval₂_eq_sum_range]
    exact h0
  have hD := congrArg δ hsum
  rw [map_sum, δ.map_zero] at hD
  have hterm : ∀ i : ℕ, δ (algebraMap R K (p.coeff i) * z ^ i) =
      ((algebraMap R K (p.coeff i) * ((i : K) * z ^ (i - 1))) : K) • δ z := fun i => by
    have hcoeff0 : δ (algebraMap R K (p.coeff i)) = 0 := by
      rw [← mul_one (algebraMap R K (p.coeff i)), ← Algebra.smul_def, δ.map_smul,
        δ.map_one_eq_zero, smul_zero]
    rw [δ.leibniz, hcoeff0, smul_zero, add_zero, deriv_pow_eq, smul_smul]
  simp_rw [hterm] at hD
  rw [← Finset.sum_smul, Finset.sum_range_succ'] at hD
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hD
  have hderiv_sum : (∑ j ∈ Finset.range p.natDegree,
      algebraMap R K (p.coeff (j + 1)) * (((j + 1 : ℕ) : K) * z ^ ((j + 1) - 1))) =
      Polynomial.aeval z p.derivative := by
    have hlt : p.derivative.natDegree < p.natDegree :=
      Polynomial.natDegree_derivative_lt hp_pos.ne'
    change _ = p.derivative.eval₂ (algebraMap R K) z
    rw [Polynomial.eval₂_eq_sum_range' (algebraMap R K) hlt z]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.add_sub_cancel, Polynomial.coeff_derivative, map_mul, map_add, map_natCast,
      map_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [hderiv_sum] at hD
  rcases smul_eq_zero.mp hD with h | h
  · exact (hderiv_ne h).elim
  · exact h

/-- Rosenlicht's exact-log theorem for finitely generated extensions with transcendence basis. -/
theorem rosenlicht_exact_log {C K : Type*} [Field C] [Field K] [CharZero K] [Algebra C K]
    (S : Finset K) (hS_gen : IntermediateField.adjoin C (S : Set K) = ⊤)
    {r : ℕ} (t : Fin r → K)
    [hK_alg : Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range t)) K]
    (D : Fin r → Derivation C K K)
    (hD : ∀ i j : Fin r, D i (t j) = if j = i then 1 else 0)
    {m : ℕ} (u : Fin m → Kˣ) (c : Fin m → C) (j₀ : Fin m) (hc₀ : c j₀ = 1) (w : K)
    (heq : ∀ i : Fin r, ∑ j : Fin m, algebraMap C K (c j) * (D i (u j : K) / (u j : K)) = D i w) :
    ∃ v : Fin m → ℤ, v j₀ ≠ 0 ∧ ∀ i : Fin r,
      ∑ j : Fin m, (v j : K) * (D i (u j : K) / (u j : K)) = 0 := by
  have : CharZero C := RingHom.charZero (algebraMap C K)
  obtain ⟨v, hv0, hv_sum⟩ := exists_int_weights_of_lin c j₀ hc₀
  let U : Kˣ := ∏ j : Fin m, (u j) ^ (v j)
  have hU_const : ∀ i : Fin r, D i (U : K) = 0 := by
    intro i
    by_contra hDiU
    let K₀ : IntermediateField C K :=
      IntermediateField.adjoin C { a : K | ∃ k : Fin r, k ≠ i ∧ t k = a }
    have hDi_K₀ : ∀ e : K₀, D i e.1 = 0 := fun e =>
      deriv_eq_zero_of_mem_adjoin (D i) (by
        rintro _ ⟨k, hki, rfl⟩
        rw [hD i k, ite_eq_right hki]) e.2
    let D_K₀ : Derivation K₀ K K := deriv_lift_intermediateField K₀ (D i) hDi_K₀
    let δ : Derivation K₀ K K := (D i (U : K))⁻¹ • D_K₀
    have hδ_U : δ (U : K) = 1 := by
      change (D i (U : K))⁻¹ • D i (U : K) = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDiU]
    have hU_trans : Transcendental K₀ (U : K) := by
      intro hU_alg
      have h0 := deriv_eq_zero_of_isAlgebraic_elem δ hU_alg
      rw [hδ_U] at h0
      exact one_ne_zero h0
    have hti_trans : Transcendental K₀ (t i) := by
      intro hti_alg
      have h0 := deriv_eq_zero_of_isAlgebraic_elem D_K₀ hti_alg
      have h1 : D_K₀ (t i) = 1 := by change D i (t i) = 1; rw [hD i i, ite_eq_left rfl]
      rw [h1] at h0
      exact one_ne_zero h0
    let E_t := IntermediateField.adjoin C (Set.range t)
    have hE_le : (E_t : Set K) ⊆ (K₀⟮t i⟯ : Set K) := by
      let F_C : IntermediateField C K :=
        { carrier := (K₀⟮t i⟯ : Set K)
          zero_mem' := (K₀⟮t i⟯).zero_mem
          one_mem' := (K₀⟮t i⟯).one_mem
          add_mem' := (K₀⟮t i⟯).add_mem
          mul_mem' := (K₀⟮t i⟯).mul_mem
          inv_mem' := fun _ hx => (K₀⟮t i⟯).inv_mem hx
          algebraMap_mem' := fun a => (K₀⟮t i⟯).algebraMap_mem (algebraMap C K₀ a) }
      have hsub : E_t ≤ F_C := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨k, rfl⟩
        by_cases hki : k = i
        · subst hki; exact IntermediateField.mem_adjoin_simple_self K₀ _
        · exact (K₀⟮t i⟯).algebraMap_mem ⟨t k, IntermediateField.subset_adjoin C _ ⟨k, hki, rfl⟩⟩
      exact hsub
    have hU_alg_ti : IsAlgebraic K₀⟮t i⟯ (U : K) := by
      rcases (hK_alg.isAlgebraic (U : K)) with ⟨p, hp0, hpa⟩
      let φ : E_t →+* K₀⟮t i⟯ :=
        { toFun := fun e => ⟨e.1, hE_le e.2⟩
          map_one' := rfl
          map_mul' _ _ := rfl
          map_zero' := rfl
          map_add' _ _ := rfl }
      have hφ_inj : Function.Injective φ := fun a b hab =>
        Subtype.ext (congrArg (Subtype.val : K₀⟮t i⟯ → K) hab)
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ_inj).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpa
    let E' := K₀⟮(U : K)⟯
    have hti_alg_U : IsAlgebraic E' (t i) := by
      have hti_rep : ∀ y : K₀⟮t i⟯, ∃ a b : K₀[X],
          Polynomial.aeval (t i) b ≠ 0 ∧ y.1 * Polynomial.aeval (t i) b = Polynomial.aeval (t i) a := by
        let S_sub : Subfield K :=
          { carrier := { x : K | ∃ a b : K₀[X],
              Polynomial.aeval (t i) b ≠ 0 ∧ x * Polynomial.aeval (t i) b = Polynomial.aeval (t i) a }
            zero_mem' := ⟨0, 1, by simp, by simp⟩
            one_mem' := ⟨1, 1, by simp, by simp⟩
            add_mem' := fun {x y} ⟨ax, bx, hbx, hx⟩ ⟨ay, by_, hby, hy⟩ =>
              ⟨ax * by_ + ay * bx, bx * by_, by simp [hbx, hby], by
                simp only [map_add, map_mul]
                linear_combination by_.aeval (t i) * hx + bx.aeval (t i) * hy⟩
            neg_mem' := fun {x} ⟨ax, bx, hbx, hx⟩ =>
              ⟨-ax, bx, hbx, by rw [map_neg, neg_mul, ← hx]⟩
            mul_mem' := fun {x y} ⟨ax, bx, hbx, hx⟩ ⟨ay, by_, hby, hy⟩ =>
              ⟨ax * ay, bx * by_, by simp [hbx, hby], by
                simp only [map_mul]
                calc (x * y) * (bx.aeval (t i) * by_.aeval (t i))
                    = (x * bx.aeval (t i)) * (y * by_.aeval (t i)) := by ring
                  _ = ax.aeval (t i) * ay.aeval (t i) := by rw [hx, hy]⟩
            inv_mem' := fun {x} ⟨ax, bx, hbx, hx⟩ => by
              by_cases hx0 : x = 0
              · exact ⟨0, 1, by simp, by simp [hx0]⟩
              · have hax0 : Polynomial.aeval (t i) ax ≠ 0 := by
                  intro h0
                  rw [h0] at hx
                  exact (mul_ne_zero hx0 hbx) hx
                refine ⟨bx, ax, hax0, ?_⟩
                calc x⁻¹ * Polynomial.aeval (t i) ax
                    = x⁻¹ * (x * Polynomial.aeval (t i) bx) := by rw [← hx]
                  _ = Polynomial.aeval (t i) bx := inv_mul_cancel_left₀ hx0 _ }
        let S_field : IntermediateField K₀ K :=
          { S_sub with
            algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp⟩ }
        have hle : K₀⟮t i⟯ ≤ S_field := by
          rw [IntermediateField.adjoin_simple_le_iff]
          exact ⟨Polynomial.X, 1, by simp, by simp⟩
        intro y
        exact hle y.2
      rcases hU_alg_ti with ⟨p, hp0, hpa⟩
      let s := Finset.range (p.natDegree + 1)
      choose a_num b_den hb_ne hab using fun l => hti_rep (p.coeff l)
      let f : ℕ → K₀[X] := fun l => a_num l * ∏ k ∈ s.erase l, b_den k
      have hB_ne : (∏ k ∈ s, Polynomial.aeval (t i) (b_den k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => hb_ne k
      have hpoly_U : (∑ l ∈ s, Polynomial.aeval (t i) (f l) * (U : K) ^ l) = 0 := by
        have hpa' : (∑ l ∈ s, (p.coeff l : K) * (U : K) ^ l) = 0 := by
          change p.eval₂ (algebraMap K₀⟮t i⟯ K) (U : K) = 0 at hpa
          rwa [Polynomial.eval₂_eq_sum_range] at hpa
        have hmulB := congrArg (· * ∏ k ∈ s, Polynomial.aeval (t i) (b_den k)) hpa'
        rw [zero_mul, Finset.sum_mul] at hmulB
        rw [← hmulB]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hprod : (∏ k ∈ s, Polynomial.aeval (t i) (b_den k)) =
            Polynomial.aeval (t i) (b_den l) * ∏ k ∈ s.erase l, Polynomial.aeval (t i) (b_den k) :=
          (Finset.mul_prod_erase s (fun k => Polynomial.aeval (t i) (b_den k)) hl).symm
        dsimp only [f]
        rw [map_mul, map_prod, hprod]
        have hterm := hab l
        symm
        calc (p.coeff l : K) * (U : K) ^ l *
                (Polynomial.aeval (t i) (b_den l) *
                  ∏ x ∈ s.erase l, Polynomial.aeval (t i) (b_den x))
            = ((p.coeff l : K) * Polynomial.aeval (t i) (b_den l)) *
                (∏ x ∈ s.erase l, Polynomial.aeval (t i) (b_den x)) * (U : K) ^ l := by ring
          _ = Polynomial.aeval (t i) (a_num l) *
                (∏ x ∈ s.erase l, Polynomial.aeval (t i) (b_den x)) * (U : K) ^ l := by rw [hterm]
      have hf_lead : f p.natDegree ≠ 0 := by
        have hlead : (p.coeff p.natDegree : K) ≠ 0 := by
          intro h0
          apply Polynomial.leadingCoeff_ne_zero.mpr hp0
          exact Subtype.ext h0
        have heval_ne : Polynomial.aeval (t i) (f p.natDegree) ≠ 0 := by
          dsimp only [f]
          rw [map_mul, map_prod, ← hab p.natDegree]
          refine mul_ne_zero (mul_ne_zero hlead (hb_ne p.natDegree)) ?_
          exact Finset.prod_ne_zero_iff.mpr fun k _ => hb_ne k
        intro h0
        apply heval_ne
        rw [h0, map_zero]
      let N : ℕ := Finset.sup s (fun l => (f l).natDegree) + 1
      let g : ℕ → K₀[X] := fun d => ∑ l ∈ s, Polynomial.C ((f l).coeff d) * Polynomial.X ^ l
      have hQ_eval : (∑ d ∈ Finset.range N, Polynomial.aeval (U : K) (g d) * (t i) ^ d) = 0 := by
        have hswap : (∑ d ∈ Finset.range N, Polynomial.aeval (U : K) (g d) * (t i) ^ d) =
            ∑ l ∈ s, Polynomial.aeval (t i) (f l) * (U : K) ^ l := by
          simp_rw [g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlt : (f l).natDegree < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (f l).natDegree) hl)
          have hfl : Polynomial.aeval (t i) (f l) =
              ∑ d ∈ Finset.range N, (algebraMap K₀ K ((f l).coeff d)) * (t i) ^ d := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap K₀ K) hlt (t i)]
          rw [hfl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [hswap, hpoly_U]
      have hg_ne : ∃ d ∈ Finset.range N, g d ≠ 0 := by
        have hne_coeff : ∃ d, (f p.natDegree).coeff d ≠ 0 := by
          by_contra h0
          apply hf_lead
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro d
          by_contra hd
          exact h0 ⟨d, hd⟩
        obtain ⟨d, hd⟩ := hne_coeff
        have hd_lt : d < N := by
          have hle : d ≤ (f p.natDegree).natDegree := Polynomial.le_natDegree_of_ne_zero hd
          have hsup : (f p.natDegree).natDegree ≤ Finset.sup s (fun l => (f l).natDegree) :=
            Finset.le_sup (f := fun l => (f l).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree))
          omega
        refine ⟨d, Finset.mem_range.mpr hd_lt, ?_⟩
        intro hg0
        have hc0 := congrArg (fun q : K₀[X] => q.coeff p.natDegree) hg0
        dsimp only [g] at hc0
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc0
        simp_rw [Polynomial.coeff_C_mul_X_pow] at hc0
        rw [Finset.sum_eq_single p.natDegree] at hc0
        · simp only [↓reduceIte] at hc0; exact hd hc0
        · intro l _ hne; simp [hne.symm]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree))).elim
      obtain ⟨d₀, hd₀_mem, hg_ne₀⟩ := hg_ne
      let coeffE : ℕ → E' := fun d => ⟨Polynomial.aeval (U : K) (g d), by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        exact E'.sum_mem fun k _ => E'.mul_mem (E'.algebraMap_mem _)
          (E'.toSubalgebra.pow_mem (IntermediateField.mem_adjoin_simple_self K₀ _) k)⟩
      let Q : E'[X] := ∑ d ∈ Finset.range N, Polynomial.C (coeffE d) * Polynomial.X ^ d
      refine ⟨Q, ?_, ?_⟩
      · intro hQ0
        have hc0 := congrArg (fun q : E'[X] => q.coeff d₀) hQ0
        dsimp only [Q] at hc0
        rw [Polynomial.finsetSum_coeff] at hc0
        simp_rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc0
        rw [Finset.sum_eq_single d₀] at hc0
        · simp only [↓reduceIte] at hc0
          have hval : Polynomial.aeval (U : K) (g d₀) = 0 := congrArg Subtype.val hc0
          exact hU_trans ⟨g d₀, hg_ne₀, hval⟩
        · intro d _ hne; simp [hne.symm]
        · intro hmem; exact (hmem hd₀_mem).elim
      · change Q.eval₂ (algebraMap E' K) (t i) = 0
        rw [← Polynomial.coe_eval₂RingHom, show Q = _ from rfl, map_sum]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        dsimp only [coeffE]
        exact hQ_eval
    let _ : FiniteDimensional E' ↥(E'⟮t i⟯) :=
      IntermediateField.adjoin.finiteDimensional hti_alg_U.isIntegral
    have hE_le_Et : (E_t : Set K) ⊆ (E'⟮t i⟯ : Set K) := by
      let F_C : IntermediateField C K :=
        { carrier := (E'⟮t i⟯ : Set K)
          zero_mem' := (E'⟮t i⟯).zero_mem
          one_mem' := (E'⟮t i⟯).one_mem
          add_mem' := (E'⟮t i⟯).add_mem
          mul_mem' := (E'⟮t i⟯).mul_mem
          inv_mem' := fun _ hx => (E'⟮t i⟯).inv_mem hx
          algebraMap_mem' := fun a =>
            (E'⟮t i⟯).algebraMap_mem (algebraMap E' _ (algebraMap K₀ E' (algebraMap C K₀ a))) }
      have hsub : E_t ≤ F_C := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨k, rfl⟩
        by_cases hki : k = i
        · subst hki; exact IntermediateField.mem_adjoin_simple_self E' _
        · exact (E'⟮t i⟯).algebraMap_mem (algebraMap K₀ E'
            ⟨t k, IntermediateField.subset_adjoin C _ ⟨k, hki, rfl⟩⟩)
      exact hsub
    have hS_alg : ∀ s ∈ S, IsAlgebraic (↥(E'⟮t i⟯)) s := fun s _ => by
      rcases hK_alg.isAlgebraic s with ⟨p, hp0, hpa⟩
      let φ : E_t →+* ↥(E'⟮t i⟯) :=
        { toFun := fun e => ⟨e.1, hE_le_Et e.2⟩
          map_one' := rfl
          map_mul' _ _ := rfl
          map_zero' := rfl
          map_add' _ _ := rfl }
      have hφ_inj : Function.Injective φ := fun a b hab =>
        Subtype.ext (congrArg (Subtype.val : ↥(E'⟮t i⟯) → K) hab)
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ_inj).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpa
    have hFD_top := finiteDimensional_adjoin_finset S hS_alg
    have h_top : IntermediateField.adjoin (↥(E'⟮t i⟯)) (S : Set K) = ⊤ := by
      rw [eq_top_iff]
      let F_C : IntermediateField C K :=
        { carrier := (IntermediateField.adjoin (↥(E'⟮t i⟯)) (S : Set K) : Set K)
          zero_mem' := (IntermediateField.adjoin _ (S : Set K)).zero_mem
          one_mem' := (IntermediateField.adjoin _ (S : Set K)).one_mem
          add_mem' := (IntermediateField.adjoin _ (S : Set K)).add_mem
          mul_mem' := (IntermediateField.adjoin _ (S : Set K)).mul_mem
          inv_mem' := fun _ hx => (IntermediateField.adjoin _ (S : Set K)).inv_mem hx
          algebraMap_mem' := fun a =>
            (IntermediateField.adjoin _ (S : Set K)).algebraMap_mem
              (algebraMap E' _ (algebraMap K₀ E' (algebraMap C K₀ a))) }
      have hle : (⊤ : IntermediateField C K) ≤ F_C := by
        rw [← hS_gen, IntermediateField.adjoin_le_iff]
        intro s hs
        exact IntermediateField.subset_adjoin _ (S : Set K) hs
      intro x _
      exact hle (by trivial)
    let e_top : ↥(IntermediateField.adjoin (↥(E'⟮t i⟯)) (S : Set K)) ≃ₗ[↥(E'⟮t i⟯)] K :=
      (IntermediateField.equivOfEq h_top).toLinearEquiv.trans
        (IntermediateField.topEquiv (F := ↥(E'⟮t i⟯)) (E := K)).toLinearEquiv
    let _ : FiniteDimensional ↥(E'⟮t i⟯) K := e_top.finiteDimensional
    let _ : FiniteDimensional E' K := FiniteDimensional.trans E' ↥(E'⟮t i⟯) K
    let e_rat : RatFunc K₀ ≃ₐ[K₀] E' := RatFunc.algEquivOfTranscendental (U : K) hU_trans
    let δ_E : Derivation K₀ E' E' := derivTransfer e_rat (ratFuncDeriv K₀)
    have hδ_E_spec : ∀ x : E', (δ_E x : K) = δ (x : K) := by
      let Δ : Derivation K₀ E' K :=
        { toFun := fun x => (δ_E x : K) - δ (x : K)
          map_add' := fun a b => by
            change (δ_E (a + b) : K) - δ ((a + b : E') : K) = _
            rw [δ_E.map_add]; push_cast; rw [δ.map_add]; ring
          map_smul' := fun r a => by
            change (δ_E (r • a) : K) - δ ((r • a : E') : K) = r • ((δ_E a : K) - δ (a : K))
            rw [δ_E.map_smul]
            change algebraMap K₀ K r * (δ_E a : K) - δ (algebraMap K₀ K r * (a : K)) = _
            rw [← Algebra.smul_def, ← Algebra.smul_def, δ.map_smul, smul_sub]
          map_one_eq_zero' := by
            change (δ_E 1 : K) - δ ((1 : E') : K) = 0
            rw [δ_E.map_one_eq_zero]; push_cast; rw [δ.map_one_eq_zero, sub_self]
          leibniz' := fun a b => by
            change (δ_E (a * b) : K) - δ ((a * b : E') : K) =
              a • ((δ_E b : K) - δ (b : K)) + b • ((δ_E a : K) - δ (a : K))
            rw [δ_E.leibniz]; push_cast; rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
            change (a : K) * (δ_E b : K) + (b : K) * (δ_E a : K) - ((a : K) * δ (b : K) + (b : K) * δ (a : K)) =
              (a : K) * ((δ_E b : K) - δ (b : K)) + (b : K) * ((δ_E a : K) - δ (a : K))
            ring }
      have hU_eq : Δ ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩ = 0 := by
        change (δ_E ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩ : K) - δ (U : K) = 0
        have he_symm : e_rat.symm ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩ =
            (RatFunc.X : RatFunc K₀) := by
          apply e_rat.injective
          rw [AlgEquiv.apply_symm_apply]
          exact (Subtype.ext (RatFunc.algEquivOfTranscendental_X (U : K) hU_trans)).symm
        have hderivX : ratFuncDeriv K₀ (RatFunc.X : RatFunc K₀) = 1 := by
          change ratFuncDeriv K₀ (algebraMap K₀[X] (RatFunc K₀) Polynomial.X) = 1
          rw [ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]
        have hδE_U : (δ_E ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩ : K) = 1 := by
          change (e_rat (ratFuncDeriv K₀ (e_rat.symm
            ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩)) : K) = 1
          rw [he_symm, hderivX, map_one]
          rfl
        rw [hδE_U, hδ_U, sub_self]
      have h_all : ∀ x : E', Δ x = 0 := by
        intro x
        have htop : IntermediateField.adjoin K₀ ({⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩} : Set E') = ⊤ := by
          apply top_unique
          intro y _
          apply IntermediateField.adjoin_induction (F := K₀) (s := {(U : K)})
            (motive := fun z hz => (⟨z,hz⟩ : E') ∈ IntermediateField.adjoin K₀
              ({⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩} : Set E')) _ _ _ _ _ y.2
          · rintro _ rfl
            exact IntermediateField.mem_adjoin_simple_self _ _
          · exact fun c => IntermediateField.algebraMap_mem _ c
          · exact fun _ _ _ _ ha hb => add_mem ha hb
          · exact fun _ _ ha => inv_mem ha
          · exact fun _ _ _ _ ha hb => mul_mem ha hb
        apply deriv_eq_zero_of_mem_adjoin Δ (S := ({⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩} : Set E'))
        · rintro _ rfl
          exact hU_eq
        · rw [htop]; trivial
      exact fun x => sub_eq_zero.mp (h_all x)
    have hδ_eq : ∑ j : Fin m, algebraMap C K (c j) * ((u j : K)⁻¹ * δ (u j : K)) = δ w := by
      have h1 := congrArg ((D i (U : K))⁻¹ * ·) (heq i)
      rw [Finset.mul_sum] at h1
      change _ = (D i (U : K))⁻¹ • D i w
      rw [smul_eq_mul]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
      change algebraMap C K (c j) * ((u j : K)⁻¹ * ((D i (U : K))⁻¹ • D i (u j : K))) =
        (D i (U : K))⁻¹ * (algebraMap C K (c j) * (D i (u j : K) / (u j : K)))
      rw [smul_eq_mul, div_eq_mul_inv]; ring
    have htrace := congrArg (Algebra.trace E' K) hδ_eq
    rw [map_sum] at htrace
    let c₀ : Fin m → K₀ := fun j => algebraMap C K₀ (c j)
    have htrace_lhs : (∑ j : Fin m, Algebra.trace E' K
        (algebraMap C K (c j) * ((u j : K)⁻¹ * δ (u j : K)))) =
        ∑ j : Fin m, algebraMap K₀ E' (c₀ j) *
          (δ_E (Algebra.norm E' (u j : K)) / Algebra.norm E' (u j : K)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : algebraMap C K (c j) = algebraMap E' K (algebraMap K₀ E' (c₀ j)) := rfl
      rw [hconst, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hnorm_ne : Algebra.norm E' (u j : K) ≠ 0 := by
        intro h0
        have h1 : Algebra.norm E' ((u j : K) * ((u j)⁻¹ : K)) = 0 := by
          rw [map_mul, h0, zero_mul]
        rw [mul_inv_cancel₀ (u j).ne_zero, map_one] at h1
        exact one_ne_zero h1
      rw [← norm_deriv E' δ δ_E hδ_E_spec (u j), mul_div_cancel_right₀ _ hnorm_ne]
    have htrace_rhs : Algebra.trace E' K (δ w) = δ_E (Algebra.trace E' K w) :=
      trace_deriv E' δ δ_E hδ_E_spec w
    rw [htrace_lhs, htrace_rhs] at htrace
    let N_rat : Fin m → RatFunc K₀ := fun j => e_rat.symm (Algebra.norm E' (u j : K))
    let W_rat : RatFunc K₀ := e_rat.symm (Algebra.trace E' K w)
    have hN_ne : ∀ j, N_rat j ≠ 0 := fun j => by
      intro h0
      apply e_rat.symm.injective.ne (show Algebra.norm E' (u j : K) ≠ 0 by
        intro hn0
        have h1 : Algebra.norm E' ((u j : K) * ((u j)⁻¹ : K)) = 0 := by
          rw [map_mul, hn0, zero_mul]
        rw [mul_inv_cancel₀ (u j).ne_zero, map_one] at h1
        exact one_ne_zero h1)
      simp [N_rat] at h0
    have heq_rat := congrArg e_rat.symm htrace
    rw [map_sum] at heq_rat
    have heq_rat' : ∑ j : Fin m, algebraMap K₀ (RatFunc K₀) (c₀ j) *
        (ratFuncDeriv K₀ (N_rat j) / N_rat j) = ratFuncDeriv K₀ W_rat := by
      have hR : e_rat.symm (δ_E (Algebra.trace E' K w)) = ratFuncDeriv K₀ W_rat := by
        change e_rat.symm (e_rat (ratFuncDeriv K₀ (e_rat.symm (Algebra.trace E' K w)))) = _
        rw [AlgEquiv.symm_apply_apply]
      rw [← hR, ← heq_rat]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_div₀, AlgEquiv.commutes]
      congr 1
      symm
      change e_rat.symm (e_rat (ratFuncDeriv K₀ (e_rat.symm (Algebra.norm E' (u j : K))))) /
          N_rat j = ratFuncDeriv K₀ (N_rat j) / N_rat j
      rw [AlgEquiv.symm_apply_apply]
    have hres := ratFunc_rosenlicht N_rat hN_ne c₀ W_rat heq_rat'
    have hres_C : ∑ j : Fin m, c j * (ratFuncOrd0 (N_rat j) : C) = 0 := by
      apply (RingHom.injective (algebraMap C K₀))
      rw [map_sum, map_zero]
      simp only [map_mul, map_intCast]
      exact hres
    have hv_ord := hv_sum (fun j => ratFuncOrd0 (N_rat j)) hres_C
    have hprod_ord : ratFuncOrd0 (∏ j : Fin m, N_rat j ^ (v j)) = 0 := by
      have hprod_ne : ∀ j ∈ Finset.univ, N_rat j ^ (v j) ≠ 0 := fun j _ => zpow_ne_zero _ (hN_ne j)
      rw [ratFuncOrd0_prod Finset.univ _ hprod_ne]
      refine (Finset.sum_congr rfl fun j _ => ratFuncOrd0_zpow (hN_ne j) (v j)).trans hv_ord
    have hprod_N : (∏ j : Fin m, N_rat j ^ (v j)) =
        algebraMap K₀[X] (RatFunc K₀) (Polynomial.X ^ Module.finrank E' K) := by
      apply e_rat.injective
      rw [map_prod]
      have hleft : (∏ j : Fin m, e_rat (N_rat j ^ (v j))) = Algebra.norm E' (U : K) := by
        simp_rw [map_zpow₀, N_rat, AlgEquiv.apply_symm_apply]
        dsimp only [U]
        rw [Units.coe_prod, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Units.val_zpow_eq_zpow_val, Algebra.norm_zpow]
      have hU_mem : Algebra.norm E' (U : K) =
          ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩ ^ Module.finrank E' K := by
        change Algebra.norm E' (algebraMap E' K
          ⟨(U : K), IntermediateField.mem_adjoin_simple_self K₀ _⟩) = _
        exact Algebra.norm_algebraMap _
      rw [hleft, hU_mem]
      rw [map_pow, map_pow]
      symm
      congr 1
      apply Subtype.ext
      change (e_rat (algebraMap K₀[X] (RatFunc K₀) Polynomial.X) : K) = (U : K)
      rw [RatFunc.algebraMap_X]
      exact RatFunc.algEquivOfTranscendental_X (U : K) hU_trans
    rw [hprod_N, ratFuncOrd0_X_pow] at hprod_ord
    have hpos : 0 < Module.finrank E' K := Module.finrank_pos
    omega
  refine ⟨v, hv0, fun i => ?_⟩
  have hU0 : D i (U : K) / (U : K) = 0 := by rw [hU_const i, zero_div]
  have hprod : D i (U : K) / (U : K) = ∑ j : Fin m, (v j : K) * (D i (u j : K) / (u j : K)) := by
    dsimp only [U]
    rw [Units.coe_prod]
    rw [prod_deriv_div (D i) Finset.univ (fun j => ((u j ^ (v j) : Kˣ) : K))
      (fun j _ => (u j ^ (v j) : Kˣ).ne_zero)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_deriv_div (D i) (u j : K) (v j) (u j).ne_zero
  exact hprod.symm.trans hU0

end Rosenlicht
end Manuscript.D26
