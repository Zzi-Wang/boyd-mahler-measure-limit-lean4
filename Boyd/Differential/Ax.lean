module

public import Boyd.Differential.Rosenlicht

@[expose] public section

/-!
# Ax's differential theorem for formal power series
-/

noncomputable section

namespace Manuscript.D26

open Polynomial MvPolynomial PowerSeries Filter Finset BigOperators
open scoped Matrix IntermediateField

open Manuscript.D23 Module

private theorem rosenlicht_finite {C K : Type*} [Field C] [Field K] [CharZero K] [Algebra C K]
    (S : Finset K) (hs : IntermediateField.adjoin C (S : Set K) = ⊤)
    {r : ℕ} (t : Fin r → K) [Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range t)) K]
    (D : Fin r → Derivation C K K) (hd : ∀ i j, D i (t j) = if j = i then 1 else 0)
    {ι : Type} [Fintype ι] (u : ι → Kˣ) (c : ι → C) (j : ι) (hc : c j = 1) (w : K)
    (he : ∀ i, ∑ k, algebraMap C K (c k) * (D i (u k : K) / (u k : K)) = D i w) :
    ∃ v : ι → ℤ, v j ≠ 0 ∧ ∀ i, ∑ k, (v k : K) * (D i (u k : K) / (u k : K)) = 0 := by
  let e := Fintype.equivFin ι
  obtain ⟨v,hv,hr⟩ := rosenlicht_exact_log S hs t D hd (u ∘ e.symm) (c ∘ e.symm)
    (e j) (by simpa using hc) w (fun i => by
      rw [← he i]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl))
  refine ⟨v ∘ e, hv, fun i => ?_⟩
  exact (Fintype.sum_equiv e _ _ (fun k => by simp)).trans (hr i)

section AxTheorem

set_option maxHeartbeats 2000000 in
/-- Ax's theorem in `F := FractionRing (PowerSeries C)`:
if `trdeg_C C(x, y) ≤ q`, `psFracDeriv x_j = x_j * psFracDeriv y_j`, and some `y_j` is non-constant,
there exists a nonzero `v : Index q` with `∑ j, v_j * psFracDeriv y_j = 0`. -/
theorem ax_theorem_powerSeries {C : Type*} [Field C] [CharZero C]
    {q : ℕ} (hq : 1 ≤ q)
    (x : Fin q → (FractionRing (PowerSeries C))ˣ)
    (y : Fin q → FractionRing (PowerSeries C))
    (hdiff : ∀ j : Fin q, psFracDeriv C (x j : FractionRing (PowerSeries C)) =
      (x j : FractionRing (PowerSeries C)) * psFracDeriv C (y j))
    (hnonconst : ∃ j : Fin q, psFracDeriv C (y j) ≠ 0)
    (htrdeg : ∀ (m : ℕ) (z : Fin m → ↥(IntermediateField.adjoin C
      (Set.range (fun j => (x j : FractionRing (PowerSeries C))) ∪ Set.range y))),
      AlgebraicIndependent C z → m ≤ q) :
    ∃ v : Index q, v ≠ 0 ∧
      (∑ j : Fin q, (ofLex v j : FractionRing (PowerSeries C)) * psFracDeriv C (y j)) = 0 := by
  classical
  let F := FractionRing (PowerSeries C)
  have : CharZero F := ⟨fun a b h => Nat.cast_injective (R := C)
    ((algebraMap C F).injective (by simpa only [map_natCast] using h))⟩
  let S_F : Finset F :=
    Finset.univ.image (fun j => (x j : F)) ∪ Finset.univ.image y
  let K := IntermediateField.adjoin C (S_F : Set F)
  have hx_mem : ∀ j : Fin q, (x j : F) ∈ K := fun j =>
    IntermediateField.subset_adjoin C _ (by simp [S_F])
  have hy_mem : ∀ j : Fin q, y j ∈ K := fun j =>
    IntermediateField.subset_adjoin C _ (by simp [S_F])
  let xK : Fin q → Kˣ := fun j =>
    Units.mkOfMulEqOne ⟨(x j : F), hx_mem j⟩
      ⟨((x j)⁻¹ : F), K.inv_mem (hx_mem j)⟩ (Subtype.ext (mul_inv_cancel₀ (x j).ne_zero))
  let yK : Fin q → K := fun j => ⟨y j, hy_mem j⟩
  let S_K : Finset K := Finset.univ.image (fun j => (xK j : K)) ∪ Finset.univ.image yK
  have hSK_gen : IntermediateField.adjoin C (S_K : Set K) = ⊤ := by
    rw [eq_top_iff]
    let L_F : IntermediateField C F :=
      { carrier := { a : F | ∃ ha : a ∈ K, (⟨a, ha⟩ : K) ∈ IntermediateField.adjoin C (S_K : Set K) }
        zero_mem' := ⟨K.zero_mem, (IntermediateField.adjoin C (S_K : Set K)).zero_mem⟩
        one_mem' := ⟨K.one_mem, (IntermediateField.adjoin C (S_K : Set K)).one_mem⟩
        add_mem' := fun {a b} ⟨ha, haK⟩ ⟨hb, hbK⟩ =>
          ⟨K.add_mem ha hb, (IntermediateField.adjoin C (S_K : Set K)).add_mem haK hbK⟩
        mul_mem' := fun {a b} ⟨ha, haK⟩ ⟨hb, hbK⟩ =>
          ⟨K.mul_mem ha hb, (IntermediateField.adjoin C (S_K : Set K)).mul_mem haK hbK⟩
        inv_mem' := fun {a} ⟨ha, haK⟩ =>
          ⟨K.inv_mem ha, (IntermediateField.adjoin C (S_K : Set K)).inv_mem haK⟩
        algebraMap_mem' := fun c =>
          ⟨K.algebraMap_mem c, (IntermediateField.adjoin C (S_K : Set K)).algebraMap_mem c⟩ }
    have hle : K ≤ L_F := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [S_F, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range] at hz
      rcases hz with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨hx_mem j, IntermediateField.subset_adjoin C _ ?_⟩
        simp [S_K, xK]
      · refine ⟨hy_mem j, IntermediateField.subset_adjoin C _ ?_⟩
        simp [S_K, yK]
    intro a _
    exact (hle a.2).2
  have : CharZero K := RingHom.charZero K.val.toRingHom
  have hS_alg_K : Algebra.IsAlgebraic (IntermediateField.adjoin C (S_K : Set K)) K := by
    rw [hSK_gen]
    refine ⟨fun a => ⟨Polynomial.X - Polynomial.C ⟨a, trivial⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩⟩
  have hS_alg_alg : Algebra.IsAlgebraic (Algebra.adjoin C (S_K : Set K)) K :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).mp hS_alg_K
  obtain ⟨u, hu_sub, hu_tb⟩ := exists_isTranscendenceBasis_subset (R := C) (A := K) (S_K : Set K)
  have hu_fin_set : u.Finite := S_K.finite_toSet.subset hu_sub
  let uFin : Finset K := hu_fin_set.toFinset
  let r : ℕ := uFin.card
  let e_fin : uFin ≃ Fin r := uFin.equivFin
  let t : Fin r → K := fun i => (e_fin.symm i).1
  have ht_range : Set.range t = u := by
    ext a
    simp only [Set.mem_range, t, uFin]
    constructor
    · rintro ⟨i, rfl⟩
      exact hu_fin_set.mem_toFinset.mp (e_fin.symm i).2
    · intro ha
      have ha' : a ∈ hu_fin_set.toFinset := hu_fin_set.mem_toFinset.mpr ha
      refine ⟨e_fin ⟨a, ha'⟩, ?_⟩
      simp
  have ht_ind : AlgebraicIndependent C t := by
    let ι : Fin r → u := fun i => ⟨t i, ht_range ▸ Set.mem_range_self i⟩
    have hinj : Function.Injective ι := by
      intro i j he
      exact e_fin.symm.injective (Subtype.ext (congrArg (fun v : u => v.val) he))
    exact hu_tb.1.comp ι hinj
  have ht_alg : Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range t)) K := by
    rw [ht_range]
    rw [IntermediateField.isAlgebraic_adjoin_iff_top]
    have hh := hu_tb.isAlgebraic
    rw [show Set.range (Subtype.val : u → K) = u from Subtype.range_coe] at hh
    exact hh
  have hr_le_q : r ≤ q := by
    let K_std := IntermediateField.adjoin C
      (Set.range (fun j => (x j : F)) ∪ Set.range y)
    have hset_eq : (Set.range (fun j => (x j : F)) ∪ Set.range y) = (S_F : Set F) := by
      simp [S_F]
    let e_std : K ≃ₐ[C] K_std := IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin C) hset_eq.symm)
    let z_std : Fin r → K_std := fun i => e_std (t i)
    have hz_ind : AlgebraicIndependent C z_std := ht_ind.map (f := e_std.toAlgHom) e_std.injective.injOn
    exact htrdeg r z_std hz_ind
  let E_t := IntermediateField.adjoin C (Set.range t)
  let eq_frac : FractionRing (MvPolynomial (Fin r) C) ≃ₐ[C] E_t := fractionRingAdjoinEquiv t ht_ind
  let D_E : Fin r → Derivation C E_t E_t := fun i => derivTransfer eq_frac (mvFracDeriv C i)
  have hD_E : ∀ i j : Fin r, D_E i ⟨t j, IntermediateField.subset_adjoin C _ ⟨j, rfl⟩⟩ =
      if j = i then 1 else 0 := by
    intro i j
    dsimp only [D_E, derivTransfer]
    have hsym : eq_frac.symm ⟨t j, IntermediateField.subset_adjoin C _ ⟨j, rfl⟩⟩ =
        algebraMap (MvPolynomial (Fin r) C) _ (MvPolynomial.X j) := by
      apply eq_frac.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (fractionRingAdjoinEquiv_X t ht_ind j).symm
    change eq_frac (mvFracDeriv C i (eq_frac.symm
      ⟨t j, IntermediateField.subset_adjoin C _ ⟨j, rfl⟩⟩)) = _
    rw [hsym, mvFracDeriv_X]
    split_ifs <;> simp
  have hS_K_alg_Et : ∀ s ∈ S_K, IsAlgebraic E_t s := fun s _ => ht_alg.isAlgebraic s
  have hEt_sup_top : E_t ⊔ IntermediateField.adjoin C (S_K : Set K) = ⊤ := by
    rw [eq_top_iff, hSK_gen]
    exact le_sup_right
  let e_sup : ↥(E_t ⊔ IntermediateField.adjoin C (S_K : Set K)) ≃ₐ[C] K :=
    (IntermediateField.equivOfEq hEt_sup_top).trans IntermediateField.topEquiv
  let D : Fin r → Derivation C K K := fun i =>
    derivTransfer e_sup (extendDerivFinset E_t (D_E i) S_K hS_K_alg_Et).1
  have hD : ∀ i j : Fin r, D i (t j) = if j = i then 1 else 0 := by
    intro i j
    let dExt := extendDerivFinset E_t (D_E i) S_K hS_K_alg_Et
    have hsym : e_sup.symm (t j) = ⟨t j, (le_sup_left : E_t ≤ _) (IntermediateField.subset_adjoin C _ ⟨j, rfl⟩)⟩ := by
      apply Subtype.ext; rfl
    change e_sup (dExt.1 (e_sup.symm (t j))) = _
    rw [hsym]
    have hval : (e_sup (dExt.1 ⟨t j, (le_sup_left : E_t ≤ _) (IntermediateField.subset_adjoin C _ ⟨j, rfl⟩)⟩) : K) =
        (dExt.1 ⟨t j, (le_sup_left : E_t ≤ _) (IntermediateField.subset_adjoin C _ ⟨j, rfl⟩)⟩ : K) := rfl
    rw [hval, dExt.2 ⟨t j, IntermediateField.subset_adjoin C _ ⟨j, rfl⟩⟩, hD_E i j]
    split_ifs <;> rfl
  let δ_t : Derivation C K F :=
    { toFun := fun z => psFracDeriv C (z : F)
      map_add' := fun a b => by
        change psFracDeriv C ((a : F) + (b : F)) = _
        rw [(psFracDeriv C).map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply]
        rw [IntermediateField.coe_smul, (psFracDeriv C).map_smul]
      map_one_eq_zero' := (psFracDeriv C).map_one_eq_zero
      leibniz' := fun a b => by
        change psFracDeriv C ((a : F) * (b : F)) =
          (a : F) * psFracDeriv C (b : F) + (b : F) * psFracDeriv C (a : F)
        rw [(psFracDeriv C).leibniz, smul_eq_mul, smul_eq_mul] }
  have hchain : ∀ z : K, δ_t z = ∑ i : Fin r, δ_t (t i) * (D i z : F) := fun z =>
    chainRule_of_isAlgebraic t D hD δ_t z
  let α : Fin r → F := fun i => δ_t (t i)
  have hα_ne : α ≠ 0 := by
    intro h0
    rcases hnonconst with ⟨j₀, hj₀⟩
    apply hj₀
    have hcz := hchain (yK j₀)
    change psFracDeriv C (y j₀) = ∑ i : Fin r, α i * (D i (yK j₀) : F) at hcz
    rw [h0] at hcz
    simpa using hcz
  let ω : Fin q → (Fin r → K) := fun j i => D i (xK j : K) / (xK j : K) - D i (yK j)
  have hα_perp : ∀ j : Fin q, ∑ i : Fin r, α i * (ω j i : F) = 0 := fun j => by
    have h1 := hchain (xK j : K)
    have h2 := hchain (yK j)
    have hx_ne : (x j : F) ≠ 0 := (x j).ne_zero
    have hderiv_eq : (∑ i : Fin r, α i * ((D i (xK j : K) : F) / (x j : F))) =
        (∑ i : Fin r, α i * (D i (yK j) : F)) := by
      have hl : (∑ i : Fin r, α i * ((D i (xK j : K) : F) / (x j : F))) =
          (δ_t (xK j : K)) / (x j : F) := by
        rw [h1, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hr : (∑ i : Fin r, α i * (D i (yK j) : F)) = δ_t (yK j) := h2.symm
      rw [hl, hr]
      change psFracDeriv C (x j : F) / (x j : F) = psFracDeriv C (y j)
      rw [hdiff j, mul_div_cancel_left₀ _ hx_ne]
    simp only [ω]
    push_cast
    calc ∑ i : Fin r, α i * ((D i (xK j : K) : F) / (x j : F) - (D i (yK j) : F))
        = ∑ i : Fin r, α i * ((D i (xK j : K) : F) / (x j : F)) -
            ∑ i : Fin r, α i * (D i (yK j) : F) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hderiv_eq
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hω_dep : ¬ LinearIndependent K ω := by
    intro hli
    have hle_rank : Fintype.card (Fin q) ≤ Module.finrank K (Fin r → K) :=
      hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hle_rank
    have hspan_top : Submodule.span K (Set.range ω) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by
        rw [Fintype.card_fin, Module.finrank_fin_fun]
        omega)
    apply hα_ne
    ext k
    have hk_mem : Pi.single k (1 : K) ∈ Submodule.span K (Set.range ω) := by
      rw [hspan_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hk_mem
    obtain ⟨β, hβ⟩ := hk_mem
    have hval : (α k : F) = ∑ i : Fin r, α i * (((Pi.single k 1 : Fin r → K) i) : F) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hval, ← hβ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc ∑ i : Fin r, α i * ((β j : F) * (ω j i : F))
        = (β j : F) * ∑ i : Fin r, α i * (ω j i : F) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hα_perp j, mul_zero]
  let S_dep : Finset (Finset (Fin q)) :=
    Finset.univ.filter fun s => ¬ LinearIndependent K (fun j : s => ω j.1)
  have hS_ne : S_dep.Nonempty := ⟨Finset.univ, by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hli => hω_dep ?_⟩
    exact hli.comp (fun j => ⟨j, Finset.mem_univ j⟩) (fun _ _ h => congrArg Subtype.val h)⟩
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image S_dep Finset.card hS_ne
  rw [Finset.mem_filter] at hI_mem
  have hI_dep : ¬ LinearIndependent K (fun j : I => ω j.1) := hI_mem.2
  have hI_ne : I.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    apply hI_dep
    subst h0
    exact linearIndependent_empty_type
  rw [Fintype.not_linearIndependent_iff] at hI_dep
  obtain ⟨g, hg_sum, hg_ne⟩ := hI_dep
  obtain ⟨j₀, hj₀_ne⟩ := hg_ne
  let γ : I → K := fun j => g j / g j₀
  have hγ₀ : γ j₀ = 1 := div_self hj₀_ne
  have hγ_sum : ∀ i : Fin r, ∑ j : I, γ j * ω j.1 i = 0 := fun i => by
    have h1 := congrFun hg_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    calc ∑ j : I, γ j * ω j.1 i
        = (g j₀)⁻¹ * ∑ j : I, g j * ω j.1 i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by dsimp [γ]; rw [div_eq_mul_inv]; ring
      _ = 0 := by rw [h1, mul_zero]
  let I' := I.erase j₀.1
  have hI'_li : LinearIndependent K (fun j : I' => ω j.1) := by
    by_contra hnot
    have hlt : I'.card < I.card := Finset.card_erase_lt_of_mem j₀.2
    have hmem : I' ∈ S_dep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle := hI_min I' hmem
    omega
  have hcomm_ω : ∀ j : Fin q, ∀ i k : Fin r, D k (ω j i) = D i (ω j k) := by
    intro j i k
    simp only [ω, Derivation.map_sub]
    have hx_sub : D k (D i (xK j : K) / (xK j : K)) = D i (D k (xK j : K) / (xK j : K)) := by
      have hxne : (xK j : K) ≠ 0 := (xK j).ne_zero
      have hdiv_eq : ∀ (δ₁ δ₂ : Derivation C K K) (a : K), a ≠ 0 →
          δ₁ (δ₂ a / a) = (a * δ₁ (δ₂ a) - δ₂ a * δ₁ a) / (a * a) := fun δ₁ δ₂ a _ => by
        rw [Derivation.leibniz_div]
        simp only [smul_eq_mul, div_eq_mul_inv, sq]
        ring
      rw [hdiv_eq (D k) (D i) (xK j : K) hxne, hdiv_eq (D i) (D k) (xK j : K) hxne,
        commute_of_isAlgebraic t D hD k i (xK j : K)]
      ring
    have hy_sub : D k (D i (yK j)) = D i (D k (yK j)) :=
      commute_of_isAlgebraic t D hD k i (yK j)
    rw [hx_sub, hy_sub]
  have hcurl : ∀ i k : Fin r,
      ∑ j : I, (D k (γ j) * ω j.1 i - D i (γ j) * ω j.1 k) = 0 := by
    intro i k
    have hi := congrArg (D k) (hγ_sum i)
    have hk := congrArg (D i) (hγ_sum k)
    rw [map_sum, Derivation.map_zero] at hi hk
    have hdiff_0 := sub_eq_zero.mpr (hi.trans hk.symm)
    rw [← Finset.sum_sub_distrib] at hdiff_0
    refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hdiff_0
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcomm_ω j.1 i k]
    ring
  have hδ_γ_eq : ∀ k : Fin r, ∑ j : I, δ_t (γ j) * (ω j.1 k : F) = 0 := by
    intro k
    have hsum : (∑ i : Fin r, α i * ((∑ j : I, (D k (γ j) * ω j.1 i - D i (γ j) * ω j.1 k) : K) : F)) = 0 := by
      simp_rw [hcurl, ZeroMemClass.coe_zero, mul_zero, Finset.sum_const_zero]
    push_cast at hsum
    simp_rw [Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    have hswap : (∑ j : I, ∑ i : Fin r, α i * ((D k (γ j) : F) * (ω j.1 i : F) -
        (D i (γ j) : F) * (ω j.1 k : F))) =
        ∑ j : I, ((D k (γ j) : F) * (∑ i : Fin r, α i * (ω j.1 i : F)) -
          (∑ i : Fin r, α i * (D i (γ j) : F)) * (ω j.1 k : F)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    rw [hswap] at hsum
    have hterms : ∀ j : I, (D k (γ j) : F) * (∑ i : Fin r, α i * (ω j.1 i : F)) -
        (∑ i : Fin r, α i * (D i (γ j) : F)) * (ω j.1 k : F) =
        - (δ_t (γ j) * (ω j.1 k : F)) := fun j => by
      rw [hα_perp j.1, mul_zero, zero_sub, ← hchain (γ j)]
    simp_rw [hterms, Finset.sum_neg_distrib, neg_eq_zero] at hsum
    exact hsum
  have hli_F : ∀ a : I' → F, (∀ k : Fin r, ∑ j : I', a j * (ω j.1 k : F) = 0) →
      ∀ j : I', a j = 0 := by
    intro a ha s
    let spanI' := Submodule.span K (Set.range (fun j : I' => ω j.1))
    let b_I' : Basis I' K spanI' := Basis.span hI'_li
    let f_top : spanI' →ₗ[K] K := b_I'.coord s
    obtain ⟨W_I', hW_I'⟩ := spanI'.exists_isCompl
    have hcompl' : IsCompl (LinearMap.range spanI'.subtype) W_I' := by
      simpa [Submodule.range_subtype] using hW_I'
    let f : (Fin r → K) →ₗ[K] K :=
      f_top ∘ₗ LinearMap.linearProjOfIsCompl W_I' spanI'.subtype Subtype.val_injective hcompl'
    let cs : Fin r → K := fun k => f (Pi.single k 1)
    have hf_eval : ∀ v : Fin r → K, f v = ∑ k : Fin r, cs k * v k := fun v => by
      have hv : v = ∑ k : Fin r, v k • Pi.single k (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hdual : ∀ j : I', ∑ k : Fin r, cs k * ω j.1 k = if j = s then 1 else 0 := fun j => by
      rw [← hf_eval (ω j.1)]
      have hmem : ω j.1 ∈ spanI' := Submodule.subset_span ⟨j, rfl⟩
      have hproj : LinearMap.linearProjOfIsCompl W_I' spanI'.subtype Subtype.val_injective hcompl'
          (ω j.1) = ⟨ω j.1, hmem⟩ :=
        LinearMap.linearProjOfIsCompl_apply_left W_I' spanI'.subtype Subtype.val_injective hcompl'
          ⟨ω j.1, hmem⟩
      have hbj : (⟨ω j.1, hmem⟩ : spanI') = b_I' j := by
        dsimp only [b_I']; rw [Basis.span_apply]
      rw [LinearMap.comp_apply, hproj, hbj]
      change b_I'.coord s (b_I' j) = _
      rw [b_I'.coord_apply, b_I'.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    have hsum_eq : ∑ k : Fin r, (cs k : F) * (∑ j : I', a j * (ω j.1 k : F)) = 0 := by
      simp_rw [ha, mul_zero, Finset.sum_const_zero]
    simp_rw [Finset.mul_sum] at hsum_eq
    rw [Finset.sum_comm] at hsum_eq
    have hleft : (∑ j : I', ∑ k : Fin r, (cs k : F) * (a j * (ω j.1 k : F))) = a s := by
      have hterm : ∀ j : I', (∑ k : Fin r, (cs k : F) * (a j * (ω j.1 k : F))) =
          a j * if j = s then 1 else 0 := fun j => by
        have hd := congrArg (fun z : K => (z : F)) (hdual j)
        push_cast at hd
        calc ∑ k : Fin r, (cs k : F) * (a j * (ω j.1 k : F))
            = a j * ∑ k : Fin r, ((cs k : F) * (ω j.1 k : F)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = a j * if j = s then 1 else 0 := by
              rw [hd]; split_ifs <;> simp
      simp_rw [hterm]
      simp [mul_ite]
    exact hleft.symm.trans hsum_eq
  have hγ_const_deriv : ∀ j : I, δ_t (γ j) = 0 := by
    let a : I' → F := fun j => δ_t (γ ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
    have ha : ∀ k : Fin r, ∑ j : I', a j * (ω j.1 k : F) = 0 := fun k => by
      have hk := hδ_γ_eq k
      have hj0_term : δ_t (γ j₀) * (ω j₀.1 k : F) = 0 := by
        rw [hγ₀, δ_t.map_one_eq_zero, zero_mul]
      have hsplit : ∑ j : I, δ_t (γ j) * (ω j.1 k : F) =
          δ_t (γ j₀) * (ω j₀.1 k : F) +
            ∑ j : I', a j * (ω j.1 k : F) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j : I => δ_t (γ j) * (ω j.1 k : F)) (Finset.mem_univ j₀)]
        congr 1
        refine Finset.sum_bij (fun j hj => ⟨j.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun z : I' => z.val) h)
        · intro j _
          refine ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, rfl⟩
          exact (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h)
        · intro _ _; rfl
      rw [hsplit, hj0_term, zero_add] at hk
      exact hk
    intro j
    by_cases hj : j = j₀
    · subst hj; rw [hγ₀, δ_t.map_one_eq_zero]
    · have hj_mem : j.1 ∈ I' := Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.2⟩
      exact hli_F a ha ⟨j.1, hj_mem⟩
  choose c_F hc_F using fun j : I => ker_psFracDeriv (hγ_const_deriv j)
  have hc_K : ∀ j : I, γ j = algebraMap C K (c_F j) := fun j => by
    apply Subtype.ext
    exact (hc_F j).symm
  have hc₀_F : c_F j₀ = 1 := by
    apply (RingHom.injective (algebraMap C F))
    rw [map_one, hc_F j₀, hγ₀]
    rfl
  let wK : K := ∑ j : I, γ j * yK j.1
  have heq_log : ∀ i : Fin r, ∑ j : I, algebraMap C K (c_F j) * (D i (xK j.1 : K) / (xK j.1 : K)) =
      D i wK := fun i => by
    have hD_wK : D i wK = ∑ j : I, γ j * D i (yK j.1) := by
      dsimp only [wK]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hγc : D i (γ j) = 0 := by
        rw [hc_K j, Algebra.algebraMap_eq_smul_one, (D i).map_smul, (D i).map_one_eq_zero, smul_zero]
      rw [(D i).leibniz, hγc, smul_zero, add_zero, smul_eq_mul]
    rw [hD_wK]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hγ_sum i)
    rw [hc_K j]
    dsimp only [ω]
    ring
  obtain ⟨vI, hvI_ne, hvI_eq⟩ := rosenlicht_finite S_K hSK_gen t D hD
    (fun j : I => xK j.1) c_F j₀ hc₀_F wK heq_log
  have hv_sum_F : ∑ j : I, (vI j : F) * psFracDeriv C (y j.1) = 0 := by
    have hchain_sum : ∑ i : Fin r, α i * ((∑ j : I, (vI j : K) * (D i (xK j.1 : K) / (xK j.1 : K)) : K) : F) = 0 := by
      simp_rw [hvI_eq, ZeroMemClass.coe_zero, mul_zero, Finset.sum_const_zero]
    push_cast at hchain_sum
    simp_rw [Finset.mul_sum] at hchain_sum
    rw [Finset.sum_comm] at hchain_sum
    refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hchain_sum
    have hxy : psFracDeriv C (y j.1) = psFracDeriv C (x j.1 : F) / (x j.1 : F) := by
      rw [hdiff j.1, mul_div_cancel_left₀ _ (x j.1).ne_zero]
    rw [hxy, show psFracDeriv C (x j.1 : F) = δ_t (xK j.1 : K) from rfl, hchain (xK j.1 : K),
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((xK j.1 : K) : F) = (x j.1 : F) from rfl]
    unfold α
    ring
  let v : Index q := toLex fun j => if h : j ∈ I then vI ⟨j, h⟩ else 0
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hvI_ne
    have h := congrFun (congrArg ofLex hv0) j₀.1
    simpa only [v, ofLex_toLex, dite_eq_left j₀.2, ofLex_zero, Pi.zero_apply] using h
  · calc ∑ j : Fin q, (ofLex v j : F) * psFracDeriv C (y j)
        = ∑ j ∈ I, (ofLex v j : F) * psFracDeriv C (y j) := by
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          intro j _ hj
          simp [v, dite_eq_right hj]
      _ = ∑ j : I, (vI j : F) * psFracDeriv C (y j.1) := by
          rw [← Finset.sum_coe_sort I]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [v]
      _ = 0 := hv_sum_F

end AxTheorem
end Manuscript.D26
