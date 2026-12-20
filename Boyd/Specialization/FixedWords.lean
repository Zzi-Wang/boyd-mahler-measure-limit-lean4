module

public import Boyd.Statement

@[expose] public section

open Filter Topology Polynomial Finset
open scoped Polynomial
noncomputable section
namespace FirstLimit.Sparse

def readWord {R : ℕ} (c : Fin R → ℤ) (e : Fin R → ℕ) : ℤ[X] :=
  ∑ i, C (c i) * X^(e i)

abbrev Positions (R : ℕ) := Bool × Fin R
def stable {R : ℕ} (e : ℕ → Positions R → ℕ) : Prop :=
  ∀ w : Positions R → ℤ,
    (∀ᶠ k in atTop, ∑ i, w i * e k i = (0:ℤ)) ∨
    (∀ᶠ k in atTop, ∑ i, w i * e k i ≠ (0:ℤ))

theorem stabilize {R : ℕ} (e : ℕ → Positions R → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ stable (e ∘ φ) := by
  let tests (k : ℕ) (w : Positions R → ℤ) := decide (∑ i, w i * e k i = 0)
  obtain ⟨a,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq tests
  refine ⟨φ,hφ,fun w => ?_⟩
  have hi := tendsto_pi_nhds.mp ht w
  rw [nhds_discrete] at hi
  have he : ∀ᶠ k in atTop, tests (φ k) w = a w := hi.eventually (p:=fun z => z = a w) (by simp)
  cases hw : a w
  · right
    filter_upwards [he] with k hk
    simpa [tests,hw] using hk
  · left
    filter_upwards [he] with k hk
    simpa [tests,hw] using hk

end FirstLimit.Sparse
