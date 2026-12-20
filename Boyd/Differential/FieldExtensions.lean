module

public import Boyd.Differential.PowerSeries

@[expose] public section

/-!
# Extension of derivations and the chain rule
-/

noncomputable section

namespace Manuscript.D26

open Polynomial MvPolynomial PowerSeries Filter Finset BigOperators
open scoped Matrix IntermediateField

section FieldDerivationInfrastructure

/-- A derivation `K → M` between `C`-algebras over a field `K` that vanishes on a generating set `S`
vanishes on `IntermediateField.adjoin C S`. -/
lemma deriv_eq_zero_of_mem_adjoin {C K M : Type*} [Field C] [Field K] [AddCommGroup M]
    [Module K M] [Module C M] [Algebra C K] [IsScalarTower C K M]
    (δ : Derivation C K M) {S : Set K} (hS : ∀ s ∈ S, δ s = 0)
    {x : K} (hx : x ∈ IntermediateField.adjoin C S) : δ x = 0 := by
  let kerF : IntermediateField C K :=
    { carrier := { y : K | δ y = 0 }
      zero_mem' := δ.map_zero
      one_mem' := δ.map_one_eq_zero
      add_mem' := fun {a b} ha hb => by change δ (a + b) = 0; rw [δ.map_add, ha, hb, add_zero]
      mul_mem' := fun {a b} ha hb => by
        change δ (a * b) = 0
        rw [δ.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      inv_mem' := fun {a} ha => by
        change δ a⁻¹ = 0
        by_cases ha0 : a = 0
        · simp [ha0, δ.map_zero]
        have h1 : δ (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha0, δ.map_one_eq_zero]
        rw [δ.leibniz, ha, smul_zero, add_zero] at h1
        have hinv : a⁻¹ • (a • δ a⁻¹) = 0 := by rw [h1, smul_zero]
        simpa only [smul_smul, inv_mul_cancel₀ ha0, one_smul] using hinv
      algebraMap_mem' := fun c => by
        change δ (algebraMap C K c) = 0
        rw [Algebra.algebraMap_eq_smul_one, δ.map_smul, δ.map_one_eq_zero, smul_zero] }
  have hle : IntermediateField.adjoin C S ≤ kerF := IntermediateField.adjoin_le_iff.mpr hS
  exact hle hx

lemma deriv_pow_eq {C K M : Type*} [Field C] [Field K] [AddCommGroup M]
    [Module K M] [Module C M] [Algebra C K] [IsScalarTower C K M]
    (δ : Derivation C K M) (x : K) (n : ℕ) :
    δ (x ^ n) = ((n : K) * x ^ (n - 1)) • δ x := by
  induction n with
  | zero => simp [δ.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, δ.leibniz, ih, smul_smul]
    cases n with
    | zero => simp
    | succ k =>
      have h1 : x * ((↑(k + 1) : K) * x ^ k) + x ^ (k + 1) =
          (↑(k + 1 + 1) : K) * x ^ (k + 1) := by
        push_cast; ring
      have hsum : (x ^ (k + 1)) • δ x + (x * (↑(k + 1) * x ^ k)) • δ x =
          (x * (↑(k + 1) * x ^ k) + x ^ (k + 1)) • δ x := by
        rw [add_smul]; abel
      calc (x ^ (k + 1)) • δ x + (x * (↑(k + 1) * x ^ k)) • δ x
          = (x * (↑(k + 1) * x ^ k) + x ^ (k + 1)) • δ x := hsum
        _ = ((↑(k + 1 + 1) : K) * x ^ (k + 1)) • δ x := by rw [h1]

/-- A `C`-derivation on a char-zero algebraic extension `K / E` vanishing on `E` is identically zero. -/
lemma deriv_eq_zero_of_isAlgebraic {C K M : Type*} [Field C] [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [Module C M] [Algebra C K] [IsScalarTower C K M]
    [Module.IsTorsionFree K M]
    (E : IntermediateField C K) [Algebra.IsAlgebraic E K]
    (δ : Derivation C K M) (hE : ∀ e : E, δ e.1 = 0) (x : K) : δ x = 0 := by
  have hint : IsIntegral E x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let p : E[X] := minpoly E x
  have hp_irr : Irreducible p := minpoly.irreducible hint
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have : CharZero E := RingHom.charZero (E.val.toRingHom)
  have hp_sep : p.Separable := hp_irr.separable
  have hderiv_ne : Polynomial.aeval x p.derivative ≠ 0 := by
    intro h0
    have hdvd : p ∣ p.derivative := minpoly.dvd E x h0
    exact hp_irr.not_isUnit (hp_sep.isUnit_of_dvd' dvd_rfl hdvd)
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval E x
  have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : K) * x ^ i) = 0 := by
    change (∑ i ∈ Finset.range (p.natDegree + 1), algebraMap E K (p.coeff i) * x ^ i) = 0
    rw [← Polynomial.eval₂_eq_sum_range]
    exact h0
  have hD := congrArg δ hsum
  rw [map_sum, δ.map_zero] at hD
  have hterm : ∀ i : ℕ, δ ((p.coeff i : K) * x ^ i) =
      (((p.coeff i : K) * ((i : K) * x ^ (i - 1))) : K) • δ x := fun i => by
    rw [δ.leibniz, hE (p.coeff i), smul_zero, add_zero, deriv_pow_eq, smul_smul]
  simp_rw [hterm] at hD
  rw [← Finset.sum_smul, Finset.sum_range_succ'] at hD
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hD
  have hderiv_sum : (∑ j ∈ Finset.range p.natDegree,
      ((p.coeff (j + 1) : K) * (((j + 1 : ℕ) : K) * x ^ ((j + 1) - 1)))) =
      Polynomial.aeval x p.derivative := by
    have hlt : p.derivative.natDegree < p.natDegree :=
      Polynomial.natDegree_derivative_lt hp_pos.ne'
    change _ = p.derivative.eval₂ (algebraMap E K) x
    rw [Polynomial.eval₂_eq_sum_range' (algebraMap E K) hlt x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.add_sub_cancel, Polynomial.coeff_derivative, map_mul, map_add, map_natCast,
      map_one, Nat.cast_add, Nat.cast_one, IntermediateField.algebraMap_apply]
    ring
  rw [hderiv_sum] at hD
  rcases smul_eq_zero.mp hD with h | h
  · exact (hderiv_ne h).elim
  · exact h

/-- Post-compose a derivation `D : Derivation C K K` with an algebra map `K →ₐ[C] L`. -/
def compDeriv {C K L : Type*} [CommRing C] [CommRing K] [CommRing L]
    [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    (D : Derivation C K K) : Derivation C K L where
  toFun x := algebraMap K L (D x)
  map_add' x y := by rw [D.map_add, map_add]
  map_smul' c x := by
    rw [D.map_smul, RingHom.id_apply, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply C K L]
    exact (Algebra.smul_def c (algebraMap K L (D x))).symm
  map_one_eq_zero' := by
    change algebraMap K L (D 1) = 0
    rw [D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    change algebraMap K L (D (x * y)) = x • algebraMap K L (D y) + y • algebraMap K L (D x)
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def]

/-- Commutator `[D₁, D₂]` of two derivations on `K` is a derivation on `K`. -/
def commDeriv {C K : Type*} [CommRing C] [CommRing K] [Algebra C K]
    (D₁ D₂ : Derivation C K K) : Derivation C K K where
  toFun x := D₁ (D₂ x) - D₂ (D₁ x)
  map_add' x y := by
    change D₁ (D₂ (x + y)) - D₂ (D₁ (x + y)) = (D₁ (D₂ x) - D₂ (D₁ x)) + (D₁ (D₂ y) - D₂ (D₁ y))
    rw [D₂.map_add, D₁.map_add, D₁.map_add, D₂.map_add]; ring
  map_smul' c x := by
    change D₁ (D₂ (c • x)) - D₂ (D₁ (c • x)) = c • (D₁ (D₂ x) - D₂ (D₁ x))
    simp only [D₁.map_smul, D₂.map_smul, smul_sub]
  map_one_eq_zero' := by
    change D₁ (D₂ 1) - D₂ (D₁ 1) = 0
    rw [D₂.map_one_eq_zero, D₁.map_zero, D₁.map_one_eq_zero, D₂.map_zero, sub_self]
  leibniz' x y := by
    change D₁ (D₂ (x * y)) - D₂ (D₁ (x * y)) =
      x • (D₁ (D₂ y) - D₂ (D₁ y)) + y • (D₁ (D₂ x) - D₂ (D₁ x))
    rw [D₂.leibniz, D₁.map_add, D₁.leibniz, D₂.map_add]
    simp only [smul_eq_mul, D₁.leibniz, D₂.leibniz]
    ring

/-- Transfer a derivation across an `AlgEquiv`. -/
def derivTransfer {C K₁ K₂ : Type*} [CommRing C] [CommRing K₁] [CommRing K₂]
    [Algebra C K₁] [Algebra C K₂] (e : K₁ ≃ₐ[C] K₂) (D : Derivation C K₁ K₁) :
    Derivation C K₂ K₂ where
  toFun x := e (D (e.symm x))
  map_add' x y := by
    change e (D (e.symm (x + y))) = e (D (e.symm x)) + e (D (e.symm y))
    rw [map_add, D.map_add, map_add]
  map_smul' c x := by
    change e (D (e.symm (c • x))) = c • e (D (e.symm x))
    rw [map_smul, D.map_smul, map_smul]
  map_one_eq_zero' := by
    change e (D (e.symm 1)) = 0
    rw [map_one, D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]

private lemma poly_finset_sum_coeff {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (d : ℕ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

open Classical in
/-- Adjoin a single algebraic element `α : L` to `E : IntermediateField C L`
and extend `D : Derivation C E E` to `E ⊔ IntermediateField.adjoin C {α}`. -/
def adjoinOneDeriv {C L : Type*} [Field C] [Field L] [CharZero L] [Algebra C L]
    (E : IntermediateField C L) (D : Derivation C E E) {α : L} (hα : IsAlgebraic E α) :
    { d : Derivation C ↥(E ⊔ IntermediateField.adjoin C ({α} : Set L))
            ↥(E ⊔ IntermediateField.adjoin C ({α} : Set L)) //
      ∀ e : E, (d ⟨e.1, (le_sup_left : E ≤ _) e.2⟩ : L) = (D e : L) } :=
  let F : IntermediateField C L := E ⊔ IntermediateField.adjoin C ({α} : Set L)
  let p : E[X] := minpoly E α
  let hp_int : IsIntegral E α := hα.isIntegral
  have hp_irr : Irreducible p := minpoly.irreducible hp_int
  have : CharZero E := RingHom.charZero (E.val.toRingHom)
  have hp_sep : p.Separable := hp_irr.separable
  have hderiv_ne : Polynomial.aeval α p.derivative ≠ 0 := by
    intro h0
    have hdvd : p ∣ p.derivative := minpoly.dvd E α h0
    exact hp_irr.not_isUnit (hp_sep.isUnit_of_dvd' dvd_rfl hdvd)
  let mapDFun : E[X] → E[X] := fun f =>
    ∑ n ∈ f.support, Polynomial.C (D (f.coeff n)) * Polynomial.X ^ n
  have hmapDFun_coeff : ∀ (f : E[X]) (n : ℕ), (mapDFun f).coeff n = D (f.coeff n) := fun f n => by
    dsimp only [mapDFun]
    rw [poly_finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Polynomial.mem_support_iff]
    split_ifs with hn
    · rfl
    · simp only [ne_eq, not_not] at hn; rw [hn, D.map_zero]
  let mapD : E[X] →ₗ[C] E[X] :=
    { toFun := mapDFun
      map_add' := fun f g => by
        ext n
        rw [Polynomial.coeff_add, hmapDFun_coeff, hmapDFun_coeff, hmapDFun_coeff,
          Polynomial.coeff_add, D.map_add]
      map_smul' := fun c f => by
        ext n
        rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply, hmapDFun_coeff, hmapDFun_coeff,
          AddMonoidAlgebra.coeff_smul_apply, D.map_smul] }
  let u : L := -(Polynomial.aeval α (mapD p)) / (Polynomial.aeval α p.derivative)
  let liftL : E[X] → L := fun f =>
    Polynomial.aeval α (mapD f) + Polynomial.aeval α f.derivative * u
  have hmapD_coeff : ∀ (f : E[X]) (n : ℕ), (mapD f).coeff n = D (f.coeff n) := hmapDFun_coeff
  have hmapD_C : ∀ c : E, mapD (Polynomial.C c) = Polynomial.C (D c) := fun c => by
    ext n
    cases n <;> simp [hmapD_coeff, D.map_zero]
  have hmapD_mul : ∀ f g : E[X], mapD (f * g) = mapD f * g + f * mapD g := by
    intro f g
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [hmapD_coeff, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add,
      Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hmapD_coeff, hmapD_coeff]
    ring
  have hlift_add : ∀ f g : E[X], liftL (f + g) = liftL f + liftL g := fun f g => by
    simp only [liftL, map_add]; ring
  have hlift_mul : ∀ f g : E[X],
      liftL (f * g) = Polynomial.aeval α f * liftL g + Polynomial.aeval α g * liftL f := by
    intro f g
    simp only [liftL, hmapD_mul, map_add, map_mul, Polynomial.derivative_mul]
    ring
  have hlift_p : liftL p = 0 := by
    dsimp only [liftL, u]
    rw [mul_div_cancel₀ _ hderiv_ne]
    ring
  have hlift_ker : ∀ f g : E[X], Polynomial.aeval α f = Polynomial.aeval α g →
      liftL f = liftL g := by
    intro f g hfg
    have hdiff0 : Polynomial.aeval α (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    obtain ⟨q, hq⟩ := minpoly.dvd E α hdiff0
    have hp0 : Polynomial.aeval α p = 0 := minpoly.aeval E α
    have h0 : liftL (f - g) = 0 := by
      rw [hq, hlift_mul, hlift_p, hp0, mul_zero, zero_mul, add_zero]
    have hfg_diff : f = g + (f - g) := by ring
    conv_lhs => rw [hfg_diff, hlift_add, h0, add_zero]
  have haeval_mem : ∀ f : E[X], Polynomial.aeval α f ∈ F := fun f => by
    change f.eval₂ (algebraMap E L) α ∈ F
    rw [Polynomial.eval₂_eq_sum_range]
    refine F.sum_mem fun i _ => F.mul_mem ((le_sup_left : E ≤ F) (f.coeff i).2)
      (F.toSubalgebra.pow_mem ((le_sup_right : IntermediateField.adjoin C ({α} : Set L) ≤ F)
        (IntermediateField.mem_adjoin_simple_self C α)) i)
  have hu_mem : u ∈ F := by
    dsimp only [u]
    exact F.div_mem (F.neg_mem (haeval_mem (mapD p))) (haeval_mem p.derivative)
  have hlift_mem : ∀ f : E[X], liftL f ∈ F := fun f =>
    F.add_mem (haeval_mem (mapD f)) (F.mul_mem (haeval_mem f.derivative) hu_mem)
  have hsurj : ∀ y : F, ∃ f : E[X], Polynomial.aeval α f = y.1 := by
    let Ssub : Subfield L :=
      { carrier := { z : L | ∃ f : E[X], Polynomial.aeval α f = z }
        zero_mem' := ⟨0, by simp⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun {a b} ⟨fa, hfa⟩ ⟨fb, hfb⟩ => ⟨fa + fb, by simp [hfa, hfb]⟩
        neg_mem' := fun {a} ⟨fa, hfa⟩ => ⟨-fa, by simp [hfa]⟩
        mul_mem' := fun {a b} ⟨fa, hfa⟩ ⟨fb, hfb⟩ => ⟨fa * fb, by simp [hfa, hfb]⟩
        inv_mem' := fun {a} ⟨fa, hfa⟩ => by
          by_cases ha0 : a = 0
          · exact ⟨0, by simp [ha0]⟩
          have hndvd : ¬ p ∣ fa := by
            intro hdvd
            rcases hdvd with ⟨q, hq⟩
            apply ha0
            rw [← hfa, hq, map_mul, minpoly.aeval E α, zero_mul]
          have hunit : IsUnit (EuclideanDomain.gcd p fa) := by
            obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p fa
            rcases hp_irr.isUnit_or_isUnit hq with hu | hqu
            · exact hu
            · exfalso; apply hndvd
              obtain ⟨qinv, hqinv⟩ := hqu.exists_right_inv
              refine dvd_trans ⟨qinv, ?_⟩ (EuclideanDomain.gcd_dvd_right p fa)
              calc EuclideanDomain.gcd p fa = EuclideanDomain.gcd p fa * 1 := (mul_one _).symm
                _ = EuclideanDomain.gcd p fa * (q * qinv) := by rw [← hqinv]
                _ = (EuclideanDomain.gcd p fa * q) * qinv := by ring
                _ = p * qinv := by rw [← hq]
          rcases hunit.exists_left_inv with ⟨c, hc⟩
          have hbez := congrArg (c * ·) (EuclideanDomain.gcd_eq_gcd_ab p fa)
          rw [hc] at hbez
          have heval := congrArg (Polynomial.aeval α) hbez
          rw [map_one, map_mul, map_add, map_mul, map_mul, minpoly.aeval E α,
            zero_mul, zero_add, hfa] at heval
          refine ⟨c * EuclideanDomain.gcdB p fa, ?_⟩
          have hmul : Polynomial.aeval α (c * EuclideanDomain.gcdB p fa) * a = 1 := by
            rw [map_mul]; linear_combination heval.symm
          exact eq_inv_of_mul_eq_one_left hmul }
    let Sfield : IntermediateField C L :=
      { Ssub with
        algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap C E c), by simp⟩ }
    have hE_le : E ≤ Sfield := fun e he => ⟨Polynomial.C ⟨e, he⟩, by simp⟩
    have hα_mem : α ∈ Sfield := ⟨Polynomial.X, by simp⟩
    have hF_le : F ≤ Sfield :=
      sup_le hE_le (IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hα_mem))
    intro y
    exact hF_le y.2
  let fn : F → F := fun y =>
    let f := (hsurj y).choose
    ⟨liftL f, hlift_mem f⟩
  have hfn_spec : ∀ y (f : E[X]), Polynomial.aeval α f = y.1 → (fn y : L) = liftL f := fun y f hf =>
    hlift_ker _ _ ((hsurj y).choose_spec.trans hf.symm)
  ⟨
    { toFun := fn
      map_add' := fun x y => by
        obtain ⟨f, hf⟩ := hsurj x
        obtain ⟨g, hg⟩ := hsurj y
        apply Subtype.ext
        change (fn (x + y) : L) = (fn x : L) + (fn y : L)
        rw [hfn_spec (x + y) (f + g) (by simp [hf, hg]),
          hfn_spec x f hf, hfn_spec y g hg, hlift_add]
      map_smul' := fun c y => by
        obtain ⟨f, hf⟩ := hsurj y
        have hcy : Polynomial.aeval α (Polynomial.C (algebraMap C E c) * f) = (c • y : F).1 := by
          rw [map_mul, Polynomial.aeval_C, hf]
          rw [Algebra.smul_def]
          rfl
        apply Subtype.ext
        change (fn (c • y) : L) = (c • fn y : F).1
        rw [hfn_spec (c • y) _ hcy, hlift_mul, Polynomial.aeval_C]
        have hC0 : liftL (Polynomial.C (algebraMap C E c)) = 0 := by
          simp only [liftL, hmapD_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero]
          have hc0 : D (algebraMap C E c) = 0 := by
            rw [← mul_one (algebraMap C E c), ← Algebra.smul_def, D.map_smul,
              D.map_one_eq_zero, smul_zero]
          simp [hc0]
        rw [hC0, mul_zero, add_zero, ← hfn_spec y f hf, Algebra.smul_def]
        rfl
      map_one_eq_zero' := by
        apply Subtype.ext
        change (fn 1 : L) = 0
        rw [hfn_spec 1 1 (by simp)]
        have h1 : mapD (1 : E[X]) = 0 := by
          rw [← Polynomial.C_1, hmapD_C, D.map_one_eq_zero, map_zero]
        simp [liftL, h1]
      leibniz' := fun x y => by
        obtain ⟨f, hf⟩ := hsurj x
        obtain ⟨g, hg⟩ := hsurj y
        apply Subtype.ext
        change (fn (x * y) : L) = (x • fn y + y • fn x : F).1
        rw [hfn_spec (x * y) (f * g) (by simp [hf, hg])]
        change liftL (f * g) = x.1 * (fn y : L) + y.1 * (fn x : L)
        rw [hlift_mul, hf, hg, hfn_spec x f hf, hfn_spec y g hg] },
    fun e => by
      change (fn ⟨e.1, (le_sup_left : E ≤ F) e.2⟩ : L) = (D e : L)
      rw [hfn_spec ⟨e.1, (le_sup_left : E ≤ F) e.2⟩ (Polynomial.C e) (by rw [Polynomial.aeval_C]; rfl)]
      simp only [liftL, hmapD_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero,
        Polynomial.aeval_C]
      rfl⟩

/-- Extend a derivation `D` on `E` to `E ⊔ adjoin C S` for any finite set `S` algebraic over `E`. -/
def extendDerivFinset {C L : Type*} [Field C] [Field L] [CharZero L] [Algebra C L]
    (E : IntermediateField C L) (D : Derivation C E E)
    (S : Finset L) (hS : ∀ s ∈ S, IsAlgebraic E s) :
    { d : Derivation C ↥(E ⊔ IntermediateField.adjoin C (S : Set L))
            ↥(E ⊔ IntermediateField.adjoin C (S : Set L)) //
      ∀ e : E, (d ⟨e.1, (le_sup_left : E ≤ _) e.2⟩ : L) = (D e : L) } := by
  classical
  apply Classical.choice
  induction S using Finset.induction with
  | empty =>
    have heq : E ⊔ IntermediateField.adjoin C ((∅ : Finset L) : Set L) = E := by
      simp
    let e : E ≃ₐ[C] ↥(E ⊔ IntermediateField.adjoin C ((∅ : Finset L) : Set L)) :=
      IntermediateField.equivOfEq heq.symm
    apply Nonempty.intro
    refine ⟨derivTransfer e D, fun x => ?_⟩
    change (e (D (e.symm ⟨x.1, (le_sup_left : E ≤ _) x.2⟩)) : L) = (D x : L)
    have hsym : e.symm ⟨x.1, (le_sup_left : E ≤ _) x.2⟩ = x := by
      apply Subtype.ext; rfl
    rw [hsym]
    rfl
  | @insert a S₀ ha ih =>
    have hS₀ : ∀ s ∈ S₀, IsAlgebraic E s := fun s hs => hS s (Finset.mem_insert_of_mem hs)
    apply Nonempty.intro
    obtain ⟨d₀, hd₀⟩ := Classical.choice (ih hS₀)
    let E₀ : IntermediateField C L := E ⊔ IntermediateField.adjoin C (S₀ : Set L)
    have hE_le : E ≤ E₀ := le_sup_left
    have ha_algE : IsAlgebraic E a := hS a (Finset.mem_insert_self a S₀)
    have ha_algE₀ : IsAlgebraic E₀ a := by
      rcases ha_algE with ⟨p, hp0, hpa⟩
      let φ : E →+* E₀ :=
        { toFun := fun e => ⟨e.1, hE_le e.2⟩
          map_one' := rfl
          map_mul' _ _ := rfl
          map_zero' := rfl
          map_add' _ _ := rfl }
      have hφ_inj : Function.Injective φ := fun x y hxy => Subtype.ext (congrArg (fun x : E₀ => x.val) hxy)
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ_inj).mpr hp0, ?_⟩
      change (p.map φ).eval₂ (algebraMap E₀ L) a = 0
      rw [Polynomial.eval₂_map]
      exact hpa
    obtain ⟨d₁, hd₁⟩ := adjoinOneDeriv E₀ d₀ ha_algE₀
    have heq : E₀ ⊔ IntermediateField.adjoin C ({a} : Set L) =
        E ⊔ IntermediateField.adjoin C ((insert a S₀ : Finset L) : Set L) := by
      rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union]
      dsimp only [E₀]
      ac_rfl
    let e : ↥(E₀ ⊔ IntermediateField.adjoin C ({a} : Set L)) ≃ₐ[C]
        ↥(E ⊔ IntermediateField.adjoin C ((insert a S₀ : Finset L) : Set L)) :=
      IntermediateField.equivOfEq heq
    refine ⟨derivTransfer e d₁, fun x => ?_⟩
    change (e (d₁ (e.symm ⟨x.1, (le_sup_left : E ≤ _) x.2⟩)) : L) = (D x : L)
    have hsym : e.symm ⟨x.1, (le_sup_left : E ≤ _) x.2⟩ = ⟨x.1, (le_sup_left : E₀ ≤ _) (hE_le x.2)⟩ := by
      apply Subtype.ext; rfl
    rw [hsym]
    have heval1 : (e (d₁ ⟨x.1, (le_sup_left : E₀ ≤ _) (hE_le x.2)⟩) : L) =
        (d₁ ⟨x.1, (le_sup_left : E₀ ≤ _) (hE_le x.2)⟩ : L) := rfl
    rw [heval1, hd₁ ⟨x.1, hE_le x.2⟩, hd₀ x]

/-- Isomorphism between `FractionRing (MvPolynomial ι C)` and `adjoin C (range t)`
for an algebraically independent family `t : ι → K`. -/
def fractionRingAdjoinEquiv {C K : Type*} [Field C] [Field K] [Algebra C K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : AlgebraicIndependent C t) :
    FractionRing (MvPolynomial ι C) ≃ₐ[C] ↥(IntermediateField.adjoin C (Set.range t)) :=
  ht.aevalEquivField

lemma fractionRingAdjoinEquiv_X {C K : Type*} [Field C] [Field K] [Algebra C K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : AlgebraicIndependent C t) (i : ι) :
    (fractionRingAdjoinEquiv t ht (algebraMap (MvPolynomial ι C) _ (MvPolynomial.X i)) : K) = t i := by
  dsimp only [fractionRingAdjoinEquiv]
  rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

/-- Chain rule for derivations on a char-zero field extension `K / C` with transcendence basis `t`. -/
theorem chainRule_of_isAlgebraic {C K L : Type*} [Field C] [Field K] [Field L]
    [CharZero K] [CharZero L] [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    {r : ℕ} (t : Fin r → K)
    [Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range t)) K]
    (D : Fin r → Derivation C K K)
    (hD : ∀ i j : Fin r, D i (t j) = if j = i then 1 else 0)
    (δ : Derivation C K L) (z : K) :
    δ z = ∑ i : Fin r, δ (t i) * algebraMap K L (D i z) := by
  let Δ : Derivation C K L :=
    δ - ∑ i : Fin r, (δ (t i)) • compDeriv (L := L) (D i)
  have ht_zero : ∀ s ∈ Set.range t, Δ s = 0 := by
    rintro _ ⟨j, rfl⟩
    change δ (t j) - (∑ i : Fin r, (δ (t i) • compDeriv (L := L) (D i))) (t j) = 0
    have hsum : (∑ i : Fin r, (δ (t i) • compDeriv (L := L) (D i))) (t j) =
        ∑ i : Fin r, δ (t i) * algebraMap K L (D i (t j)) := by
      rw [← FunLike.coeAddMonoidHom_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change δ (t i) • algebraMap K L (D i (t j)) = _
      rw [smul_eq_mul]
    rw [hsum]
    simp_rw [hD, apply_ite (algebraMap K L), map_one, map_zero, mul_ite, mul_one, mul_zero]
    simp
  have hE_zero : ∀ e : IntermediateField.adjoin C (Set.range t), Δ e.1 = 0 := fun e =>
    deriv_eq_zero_of_mem_adjoin Δ ht_zero e.2
  have hz := deriv_eq_zero_of_isAlgebraic (IntermediateField.adjoin C (Set.range t)) Δ hE_zero z
  have hsumz : (∑ i : Fin r, (δ (t i) • compDeriv (L := L) (D i))) z =
      ∑ i : Fin r, δ (t i) * algebraMap K L (D i z) := by
    rw [← FunLike.coeAddMonoidHom_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change δ (t i) • algebraMap K L (D i z) = _
    rw [smul_eq_mul]
  have hz' : δ z - ∑ i : Fin r, δ (t i) * algebraMap K L (D i z) = 0 := by
    change δ z - (∑ i : Fin r, (δ (t i) • compDeriv (L := L) (D i))) z = 0 at hz
    rwa [hsumz] at hz
  exact sub_eq_zero.mp hz'

/-- Coordinate derivations extended from a transcendence basis pairwise commute on `K`. -/
theorem commute_of_isAlgebraic {C K : Type*} [Field C] [Field K] [CharZero K] [Algebra C K]
    {r : ℕ} (t : Fin r → K)
    [Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range t)) K]
    (D : Fin r → Derivation C K K)
    (hD : ∀ i j : Fin r, D i (t j) = if j = i then 1 else 0)
    (i k : Fin r) (z : K) : D i (D k z) = D k (D i z) := by
  let Δ : Derivation C K K := commDeriv (D i) (D k)
  have ht_zero : ∀ s ∈ Set.range t, Δ s = 0 := by
    rintro _ ⟨j, rfl⟩
    change D i (D k (t j)) - D k (D i (t j)) = 0
    rw [hD k j, hD i j]
    split_ifs <;> simp only [Derivation.map_one_eq_zero, Derivation.map_zero, sub_self]
  have hE_zero : ∀ e : IntermediateField.adjoin C (Set.range t), Δ e.1 = 0 := fun e =>
    deriv_eq_zero_of_mem_adjoin Δ ht_zero e.2
  exact sub_eq_zero.mp
    (deriv_eq_zero_of_isAlgebraic (IntermediateField.adjoin C (Set.range t)) Δ hE_zero z)

end FieldDerivationInfrastructure

end Manuscript.D26
