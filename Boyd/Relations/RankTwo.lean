module

public import Boyd.Relations.RankZeroAndOne

@[expose] public section

open Polynomial
open scoped Polynomial

noncomputable section
namespace Manuscript.D26
open Manuscript.D23

/-- Eliminate a single variable over a factorial coefficient ring. -/
theorem coprime_eliminant {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hc : IsRelPrime f g) :
    ∃ r : R, r ≠ 0 ∧ ∃ A B : R[X], C r = A * f + B * g := by
  by_cases hd : 0 < g.natDegree + f.natDegree
  · let _ : NormalizedGCDMonoid R := Classical.choice inferInstance
    exact ⟨_, polyResultant_ne_zero_of_isRelPrime_frac hf hg
      (isRelPrime_fraction_map_of_isRelPrime hf hc), polyResultant_mem_ideal hd le_rfl le_rfl⟩
  · have he := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
    exact ⟨f.coeff 0, fun h => hf (he.trans (by rw [h, map_zero])), 1, 0, by
      rw [one_mul, zero_mul, add_zero, ← he]⟩

private abbrev L := Laurent (Index 2)
private def Xv (u : Index 2) : L := AddMonoidAlgebra.single u 1
private def emb (u v : Index 2) : ℤ[X][X] →+* L :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom L) (Xv u)) (Xv v)

private theorem Xv_add (u v : Index 2) : Xv (u + v) = Xv u * Xv v := by
  rw [Xv, Xv, Xv, AddMonoidAlgebra.single_mul_single, one_mul]

private theorem Xv_pow (u : Index 2) (n : ℕ) : Xv (n • u) = Xv u ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; rfl
  | succ n ih => rw [succ_nsmul, Xv_add, ih, pow_succ]

private theorem Xv_unit (u : Index 2) : IsUnit (Xv u) :=
  FirstLimit.single_pm_isUnit (Or.inl rfl) _

private theorem clear_two (u v : Index 2)
    (h : ∀ w : Index 2, ∃ a b : ℤ, w = a • u + b • v) (P : L) :
    ∃ (f : ℤ[X][X]) (d : L), IsUnit d ∧ d ∈ Set.range (emb u v) ∧ emb u v f = P * d := by
  have mon (a b : ℕ) : Xv (a • u + b • v) ∈ Set.range (emb u v) := by
    refine ⟨C (X ^ a) * X ^ b, ?_⟩
    simp only [emb, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, Xv_add, Xv_pow]
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 1, isUnit_one, ⟨1, map_one _⟩, by simp⟩
  | add p q hp hq =>
    obtain ⟨f,d,hd,⟨D,hD⟩,hf⟩ := hp
    obtain ⟨g,c,hc,⟨C',hC⟩,hg⟩ := hq
    exact ⟨f*C' + g*D,d*c,hd.mul hc,⟨D*C',by rw [map_mul,hD,hC]⟩,by
      rw [map_add,map_mul,map_mul,hf,hg,hD,hC]; ring⟩
  | single w r =>
    obtain ⟨a,b,hw⟩ := h w
    let t := (-a).toNat • u + (-b).toNat • v
    have he : w + t = a.toNat • u + b.toNat • v := by
      rw [hw]
      unfold t
      simp only [← natCast_zsmul]
      rw [add_add_add_comm, ← add_smul, ← add_smul,
        show a + ((-a).toNat : ℤ) = a.toNat by omega,
        show b + ((-b).toNat : ℤ) = b.toNat by omega]
    obtain ⟨f,hf⟩ := mon a.toNat b.toNat
    refine ⟨(r : ℤ[X][X]) * f, Xv t, Xv_unit _, mon _ _, ?_⟩
    rw [map_mul, map_intCast, hf, ← he, Xv_add, ← mul_assoc]
    have hr : (r : L) * Xv w = AddMonoidAlgebra.single w r := by
      rw [← zsmul_eq_mul, Xv, AddMonoidAlgebra.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
    rw [hr]

private theorem finite_coordinate (u v : Index 2)
    (h : ∀ w : Index 2, ∃ a b : ℤ, w = a • u + b • v)
    {P Q : L} (hp : P ≠ 0) (hq : Q ≠ 0) (hc : IsRelPrime P Q) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ φ : L →+* ℂ, φ P = 0 → φ Q = 0 → φ (Xv u) ∈ S := by
  obtain ⟨f,d,hd,_,hf⟩ := clear_two u v h P
  obtain ⟨g,c,hc',_,hg⟩ := clear_two u v h Q
  have hf0 : f ≠ 0 := fun hz => mul_ne_zero hp hd.ne_zero (hf.symm.trans (by rw [hz,map_zero]))
  have hg0 : g ≠ 0 := fun hz => mul_ne_zero hq hc'.ne_zero (hg.symm.trans (by rw [hz,map_zero]))
  obtain ⟨F,G,D,hFG,hF,hG⟩ := UniqueFactorizationMonoid.exists_reduced_factors f hf0 g
  have hD : IsUnit (emb u v D) := hc
    (hd.dvd_mul_right.mp (hf ▸ map_dvd (emb u v) (show D ∣ f from ⟨F,hF.symm⟩)))
    (hc'.dvd_mul_right.mp (hg ▸ map_dvd (emb u v) (show D ∣ g from ⟨G,hG.symm⟩)))
  obtain ⟨r,hr,A,B,hAB⟩ := coprime_eliminant
    (show F ≠ 0 from fun h => hf0 (by rw [← hF,h,mul_zero]))
    (show G ≠ 0 from fun h => hg0 (by rw [← hG,h,mul_zero])) hFG
  let R := r.map (Int.castRingHom ℂ)
  refine ⟨{x | R.IsRoot x}, Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hr), ?_⟩
  intro φ hP hQ
  let ψ := φ.comp (emb u v)
  have hne : ψ D ≠ 0 := (hD.map φ).ne_zero
  have hzero : ψ (C r) = 0 := by
    have h1 : ψ (D * F) = 0 := by rw [hF, RingHom.comp_apply, hf, map_mul, hP, zero_mul]
    have h2 : ψ (D * G) = 0 := by rw [hG, RingHom.comp_apply, hg, map_mul, hQ, zero_mul]
    rw [map_mul] at h1 h2
    rw [hAB, map_add, map_mul, map_mul, (mul_eq_zero.mp h1).resolve_left hne,
      (mul_eq_zero.mp h2).resolve_left hne, mul_zero, mul_zero, add_zero]
  change R.eval (φ (Xv u)) = 0
  have he : ψ.comp C = eval₂RingHom (Int.castRingHom ℂ) (φ (Xv u)) := by
    ext <;> simp [ψ, emb]
  rw [show R = _ from rfl, eval_map, ← coe_eval₂RingHom, ← he]
  exact hzero

theorem pairRelations_two (P Q : Laurent (Index 2)) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hc : IsRelPrime P Q) : PairRelations P Q := by
  classical
  let u : Index 2 := toLex ![1, 0]
  let v : Index 2 := toLex ![0, 1]
  have h (w : Index 2) : ∃ a b : ℤ, w = a • u + b • v := by
    refine ⟨ofLex w 0, ofLex w 1, ?_⟩
    apply ofLex.injective
    funext i
    change ofLex w i = ofLex w 0 * (![1,0] : Fin 2 → ℤ) i +
      ofLex w 1 * (![0,1] : Fin 2 → ℤ) i
    fin_cases i <;> simp
  obtain ⟨S,hS,hx⟩ := finite_coordinate u v h hp hq hc
  obtain ⟨T,hT,hy⟩ := finite_coordinate v u (by
    intro w
    obtain ⟨a,b,he⟩ := h w
    exact ⟨b,a,he.trans (add_comm _ _)⟩) hp hq hc
  let coePair (p : ℂˣ × ℂˣ) : ℂ × ℂ := (p.1, p.2)
  have hi : Function.Injective coePair := fun _ _ he =>
    Prod.ext (Units.ext (congrArg Prod.fst he)) (Units.ext (congrArg Prod.snd he))
  obtain ⟨B,hB,hr⟩ := finite_relations_of_finite_torus_points ((hS.prod hT).preimage hi.injOn)
  let vec (p : ℤ × ℤ) : Index 2 := p.1 • u + p.2 • v
  refine ⟨B.image vec, ?_, ?_⟩
  · intro w hw
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hw
    intro hz
    have he (i : Fin 2) : p.1 * (![1,0] : Fin 2 → ℤ) i +
        p.2 * (![0,1] : Fin 2 → ℤ) i = 0 := congrArg (fun w : Index 2 => ofLex w i) hz
    have h0 : p = 0 := Prod.ext (by simpa using he 0) (by simpa using he 1)
    exact hB (h0 ▸ hp')
  · intro ψ z hz hP hQ
    let φ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z).comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ ψ)
    have ev (w : Index 2) : φ (Xv w) = ((z ^ ψ w : ℂˣ) : ℂ) := by
      change LaurentPolynomial.eval₂ _ _ (AddMonoidAlgebra.mapDomain ψ
        (AddMonoidAlgebra.single w 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.eval₂_C_mul_T, map_one, one_mul]
    have hu := hx φ hP hQ
    have hv := hy φ hP hQ
    rw [ev] at hu hv
    obtain ⟨p,hp',he⟩ := hr z (ψ u) (ψ v) (by
      intro hh
      obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hh
      exact hz (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val he⟩)) ⟨hu,hv⟩
    refine ⟨vec p, Finset.mem_image_of_mem _ hp', ?_⟩
    unfold vec
    rw [map_add, map_zsmul, map_zsmul]
    change p.1 * ψ u + p.2 * ψ v = 0
    rw [mul_comm p.1, mul_comm p.2, he]

end Manuscript.D26
