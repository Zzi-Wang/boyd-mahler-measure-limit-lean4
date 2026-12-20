module

public import Boyd.Entropy.Collision

@[expose] public section

open Real Finset
noncomputable section
namespace Manuscript.D23

/- Sparse_Quotients.tex, Lemma le:entropy. Γ →₀ ℤ represents the
integer group ring by its coefficient function. -/
variable {Γ : Type*} [AddCommGroup Γ]

def conv (A : Γ →₀ ℤ) (f : Γ → ℝ) (x : Γ) : ℝ :=
  A.sum fun i a => (a:ℝ)*f (x-i)

def length (A : Γ →₀ ℤ) : ℝ := A.sum fun _ a => |(a:ℝ)|

def Separated (f g : Γ → ℝ) : Prop :=
  ∀ A B : Γ →₀ ℤ, conv A f + conv B g = 0 ∨
    1 ≤ ⨆ x, |conv A f x + conv B g x|

variable [DecidableEq Γ]
def delta (I : Finset Γ) {M : ℕ} (ω ω' : I × Bool → Alphabet M) (b : Bool) : Γ →₀ ℤ :=
  Finsupp.onFinset I
    (fun i => if h : i ∈ I then val (ω (⟨i,h⟩,b))-val (ω' (⟨i,h⟩,b)) else 0)
    (by intro i hi; by_contra hn; simp [hn] at hi)

omit [AddCommGroup Γ] in
theorem delta_at (I : Finset Γ) {M : ℕ} (ω ω' : I × Bool → Alphabet M)
    (b : Bool) (i : I) :
    delta I ω ω' b i.val = val (ω (i,b))-val (ω' (i,b)) := by
  simp [delta,i.property]

omit [AddCommGroup Γ] in
theorem delta_len (I : Finset Γ) {M : ℕ} (ω ω' : I × Bool → Alphabet M) (b : Bool) :
    length (delta I ω ω' b) ≤ 2*(M:ℝ)*I.card := by
  have hs : (delta I ω ω' b).support ⊆ I := Finsupp.support_onFinset_subset
  unfold length
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp),← Finset.sum_coe_sort]
  have h (i : I) (_ : i ∈ univ) : |(delta I ω ω' b i.val:ℝ)| ≤ 2*(M:ℝ) := by
    rw [delta_at,Int.cast_sub]
    apply (abs_sub _ _).trans
    linarith [val_bound (ω (i,b)),val_bound (ω' (i,b))]
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] using sum_le_sum h

theorem delta_conv (I : Finset Γ) {M : ℕ} (ω ω' : I × Bool → Alphabet M)
    (f g : Γ → ℝ) (x : Γ) :
    conv (delta I ω ω' true) f x + conv (delta I ω ω' false) g x =
      linear (row I f g x) (coord (I × Bool) M) ω -
        linear (row I f g x) (coord (I × Bool) M) ω' := by
  have he (b : Bool) (u : Γ → ℝ) :
      conv (delta I ω ω' b) u x =
        ∑ i : I, ((val (ω (i,b)):ℝ) - val (ω' (i,b))) * u (x-i.val) := by
    have hs : (delta I ω ω' b).support ⊆ I := Finsupp.support_onFinset_subset
    unfold conv
    rw [Finsupp.sum_of_support_subset _ hs _ (by simp),← Finset.sum_coe_sort]
    simp_rw [delta_at,Int.cast_sub]
  rw [he,he,linear,linear,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,row,coord,Bool.false_eq_true,↓reduceIte]
  ring

omit [DecidableEq Γ] in
/-- The actual discrete separation lemma, with K, M, J, U and k_j as printed.
No restriction to a cyclic group or to a fixed numerical energy. -/
theorem discrete_separation (f g : Γ → ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hf : Summable (fun i => (f i)^2)) (hg : Summable (fun i => (g i)^2))
    (he : (∑' i, (f i)^2)+(∑' i, (g i)^2) ≤ K) (hs : Separated f g) :
    ∃ A B : Γ →₀ ℤ, (A ≠ 0 ∨ B ≠ 0) ∧ length A + length B ≤ C₀ K ∧
      conv A f + conv B g = 0 := by
  classical
  obtain ⟨I,hI,ω,ω',hne,hY⟩ :=
    collision f g hK (hf.add hg) (by unfold energy;rw [hf.tsum_add hg];exact he)
  let A := delta I ω ω' true
  let B := delta I ω ω' false
  refine ⟨A,B,?_,?_,?_⟩
  · by_contra! h
    apply hne
    funext ⟨i,b⟩
    have hz : delta I ω ω' b = 0 := by cases b;exact h.2;exact h.1
    have hx := delta_at I ω ω' b i
    rw [hz,zero_apply] at hx
    apply Fin.ext
    unfold val at hx
    omega
  · have h' : 4*(alphabet K:ℝ)*I.card ≤ C₀ K := by exact_mod_cast hI
    unfold A B
    linarith [delta_len I ω ω' true,delta_len I ω ω' false]
  · rcases hs A B with hh|hh
    · exact hh
    have hsup : (⨆ x, |conv A f x + conv B g x|) ≤ 1/2 := by
      apply ciSup_le
      intro x
      rw [show conv A f x + conv B g x = _ from delta_conv I ω ω' f g x]
      exact same_digit (hY x)
    linarith

end Manuscript.D23
