module

public import Boyd.Specialization.LaurentFactorization

@[expose] public section

open Polynomial Filter
open scoped Polynomial
noncomputable section
namespace FirstLimit.Sparse
variable {R : ℕ} {e : ℕ → Positions R → ℕ}

theorem flip_dvd {a b : AlgebraZ e} (h : a ∣ invert b) : invert a ∣ b := by
  have hd := map_dvd invert h
  rwa [invert_twice] at hd

theorem cancel_pair (hs : stable e) {U V : AlgebraZ e} (hU : U ≠ 0) (hV : V ≠ 0)
    (h : U * invert U = V * invert V) :
    ∃ A B D : AlgebraZ e, A ≠ 0 ∧ B ≠ 0 ∧ D ≠ 0 ∧ IsRelPrime A B ∧
      D*A = U ∧ D*B = V ∧ Associated A (invert B) ∧ IsRelPrime A (invert A) := by
  let _ := lattice_ufd hs
  obtain ⟨a,b,d,hab,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors U hU V
  have hd := left_ne_zero_of_mul hU
  have hdi : invert d ≠ 0 := fun hz => hd (by rw [← invert_twice d,hz,map_zero])
  rw [_root_.map_mul,_root_.map_mul,mul_mul_mul_comm d a, mul_mul_mul_comm d b] at h
  have h' := mul_left_cancel₀ (mul_ne_zero hd hdi) h
  have ha : a ∣ invert b := hab.dvd_of_dvd_mul_left (by rw [← h'];exact dvd_mul_right _ _)
  have hb : b ∣ invert a := hab.symm.dvd_of_dvd_mul_left (by rw [h'];exact dvd_mul_right _ _)
  exact ⟨a,b,d,right_ne_zero_of_mul hU,right_ne_zero_of_mul hV,hd,hab,rfl,rfl,
    associated_of_dvd_dvd ha (flip_dvd hb),hab.of_dvd_right (flip_dvd ha)⟩

end FirstLimit.Sparse
