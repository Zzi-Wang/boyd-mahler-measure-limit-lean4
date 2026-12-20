module

public import Boyd.Entropy.UniformSamples
public import Boyd.Entropy.TotalEntropy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Finset
noncomputable section
namespace Manuscript.D23

variable {Γ : Type*} [AddCommGroup Γ]
def energy (f g : Γ → ℝ) (x : Γ) := (f x)^2 + (g x)^2

def row (I : Finset Γ) (f g : Γ → ℝ) (x : Γ) (p : I × Bool) : ℝ :=
  if p.2 then f (x-p.1.val) else g (x-p.1.val)

theorem row_sq (I : Finset Γ) (f g : Γ → ℝ) (M : ℕ) (x : Γ) :
    varianceProxy M (row I f g x) = localV M I (energy f g) x := by
  rw [varianceProxy,localV,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,row,energy, Bool.false_eq_true,↓reduceIte]
  rw [sum_coe_sort I (fun i => f (x-i)^2+g (x-i)^2)]

/-- Line 105, square summability gives finite support after rounding,
simultaneously for the finitely many possible inputs. -/
theorem rounded_finite (I : Finset Γ) (M : ℕ) (f g : Γ → ℝ)
    (ha : Summable (energy f g)) :
    ∃ S : Finset Γ, ∀ x ∉ S, ∀ ω, output (I × Bool) M (row I f g x) ω = 0 := by
  classical
  let J := I × Bool
  have hv (ω : J → Alphabet M) : Summable
      (fun x => (linear (row I f g x) (coord J M) ω)^2) := by
    let c : ℝ := ∑ i : J, coord J M i ω ^ 2
    have hc : 0 ≤ c := sum_nonneg fun i _ => sq_nonneg _
    let K := ∑' x, energy f g x
    have hp (x : Γ) : 0 ≤ energy f g x := by unfold energy;positivity
    apply summable_of_sum_le (fun x => sq_nonneg _)
      (c:=((I.card:ℝ)*(1^2*K))*c)
    intro S
    have h := local_total 1 I S ha hp (le_refl K)
    push_cast at h
    apply le_trans _ (mul_le_mul_of_nonneg_right h hc)
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    have hsq := row_sq I f g 1 x
    simp only [varianceProxy,Nat.cast_one,one_pow,one_mul] at hsq
    rw [← hsq]
    exact Finset.sum_mul_sq_le_sq_mul_sq univ _ _
  have hev : ∀ᶠ x in cofinite, ∀ ω, output J M (row I f g x) ω = 0 := by
    rw [eventually_all]
    intro ω
    filter_upwards [(hv ω).tendsto_cofinite_zero.eventually
      (Iio_mem_nhds (by norm_num : (0:ℝ)<1/16))] with x hx
    let z := linear (row I f g x) (coord J M) ω
    change z^2 < 1/16 at hx
    change digit z = 0
    by_contra hne
    have hh : (1:ℝ) ≤ |(digit z:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rcases threshold le_rfl hh with h|h <;> nlinarith
  let S := (eventually_cofinite.mp hev).toFinset
  exact ⟨S,fun x hx => by simpa [S] using hx⟩

def C₀ (K : ℝ) := let M := alphabet K; 4*M*U (idx K M (depth K M))

theorem collision (f g : Γ → ℝ) {K : ℝ} (hK : 1 ≤ K) (ha : Summable (energy f g))
    (ht : ∑' x, energy f g x ≤ K) :
    ∃ I : Finset Γ, 4*alphabet K*I.card ≤ C₀ K ∧
      ∃ ω ω' : I × Bool → Alphabet (alphabet K), ω ≠ ω' ∧
        ∀ x, output (I × Bool) (alphabet K) (row I f g x) ω =
          output (I × Bool) (alphabet K) (row I f g x) ω' := by
  classical
  let M := alphabet K
  obtain ⟨I,_,hb,hcmp⟩ := comparison _ hK ha
    (fun i => by unfold energy;positivity) ht M rfl
  obtain ⟨S,hS⟩ := rounded_finite I M f g ha
  let J := I × Bool
  let Y (x : Γ) := output J M (row I f g x)
  let H (x : Γ) := ent (sample J M) (Y x)
  have hbnd (x : Γ) := output_bounds J M (row I f g x)
  simp only [J,row_sq] at hbnd
  have hl := hcmp S H (fun x => (hbnd x).1) (fun x => (hbnd x).2)
  let report (ω : J → Alphabet M) (j : S) := Y j.val ω
  have hn : ¬Function.Injective report := by
    intro hinj
    have h := subadditive report (sample_point J M) hinj
    change log (Fintype.card (J → Alphabet M)) ≤ ∑ j : S, H j.val at h
    rw [sum_coe_sort S H,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at h
    have hc : Fintype.card J = 2*I.card := by unfold J; simp [mul_comm]
    rw [hc] at h
    push_cast at h
    exact (not_le.mpr hl) h
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨ω,ω',he,hne⟩ := hn
  refine ⟨I,Nat.mul_le_mul_left _ hb,ω,ω',hne,fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact congrFun he ⟨x,hx⟩
  · rw [hS x hx,hS x hx]

end Manuscript.D23
