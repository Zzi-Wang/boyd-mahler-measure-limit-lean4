module

public import Boyd.Specialization.FixedWords

@[expose] public section

open Filter Topology Module
noncomputable section
namespace FirstLimit.Sparse
variable {R : ℕ}

abbrev VectorZ (R : ℕ) := Positions R → ℤ

def evalZ (w : Positions R → ℕ) : VectorZ R →ₗ[ℤ] ℤ where
  toFun u := ∑ i, u i * w i
  map_add' u v := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_assoc,Finset.mul_sum]

def relations (e : ℕ → Positions R → ℕ) : Submodule ℤ (VectorZ R) where
  carrier := {u | ∀ᶠ k in atTop, evalZ (e k) u = 0}
  add_mem' := by
    intro a b ha hb
    change ∀ᶠ k in atTop, evalZ (e k) (a+b) = 0
    exact (Filter.Eventually.and ha hb).mono fun k hk => by rw [map_add,hk.1,hk.2,zero_add]
  zero_mem' := Eventually.of_forall fun k => map_zero _
  smul_mem' := by
    intro c a ha
    change ∀ᶠ k in atTop, evalZ (e k) (c • a) = 0
    exact Filter.Eventually.mono ha (fun k hk => by rw [map_smul,hk,smul_zero])

abbrev Lattice (e : ℕ → Positions R → ℕ) := VectorZ R ⧸ relations e

theorem factors (e : ℕ → Positions R → ℕ) :
    ∀ᶠ k in atTop, relations e ≤ LinearMap.ker (evalZ (e k)) := by
  obtain ⟨S,hS,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (relations e))
  have h : ∀ᶠ k in atTop, ∀ u ∈ S, evalZ (e k) u = 0 := by
    rw [eventually_all_finite hS]
    intro u hu
    change u ∈ relations e
    rw [← he]
    exact Submodule.subset_span hu
  filter_upwards [h] with k hk
  rw [← he,Submodule.span_le]
  exact fun u hu => LinearMap.mem_ker.mpr (hk u hu)

def spec (e : ℕ → Positions R → ℕ) (k : ℕ) : Lattice e →ₗ[ℤ] ℤ := by
  classical
  exact if h : relations e ≤ LinearMap.ker (evalZ (e k)) then
    (relations e).liftQ (evalZ (e k)) h else 0

theorem spec_mk (e : ℕ → Positions R → ℕ) :
    ∀ᶠ k in atTop, ∀ u : VectorZ R, spec e k (Submodule.Quotient.mk u) = evalZ (e k) u := by
  filter_upwards [factors e] with k hk u
  simp only [spec,dite_eq_left hk,Submodule.liftQ_apply]

theorem avoids {e : ℕ → Positions R → ℕ} (hs : stable e) (v : Lattice e) (hv : v ≠ 0) :
    ∀ᶠ k in atTop, spec e k v ≠ 0 := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (relations e) v
  have hh : u ∉ relations e := mt (Submodule.Quotient.mk_eq_zero _).mpr hv
  rcases hs u with h|h
  · exact (hh h).elim
  filter_upwards [spec_mk e,h] with k hk he
  rw [hk]
  exact he

theorem torsionfree {e : ℕ → Positions R → ℕ} (hs : stable e) :
    Module.IsTorsionFree ℤ (Lattice e) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r v hv
  by_cases hz : v = 0
  · exact Or.inr hz
  obtain ⟨k,hk⟩ := (avoids hs v hz).exists
  have h := congrArg (spec e k) hv
  rw [map_smul,map_zero,smul_eq_mul] at h
  exact Or.inl ((mul_eq_zero.mp h).resolve_right hk)

def tag (e : ℕ → Positions R → ℕ) (i : Positions R) : Lattice e :=
  Submodule.Quotient.mk (Pi.single i (1:ℤ))

theorem tag_eval (e : ℕ → Positions R → ℕ) :
    ∀ᶠ k in atTop, ∀ i, spec e k (tag e i) = e k i := by
  filter_upwards [spec_mk e] with k hk i
  rw [tag,hk]
  simp [evalZ,Pi.single_apply,ite_mul]

theorem free_lattice {e : ℕ → Positions R → ℕ} (hs : stable e) :
    Module.Free ℤ (Lattice e) := by
  let _ := torsionfree hs
  exact Module.free_of_finite_type_torsion_free'

end FirstLimit.Sparse
