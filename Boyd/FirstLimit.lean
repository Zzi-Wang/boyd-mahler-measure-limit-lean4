module

public import Boyd.Curves.CommonComponents
public import Boyd.Attainment.Trinomials

@[expose] public section

/-!
# The irreducible form of Boyd's first-limit-point conjecture

The spectrum consists of multiplicative Mahler measures of irreducible
integer polynomials with nonzero constant coefficient and reversal different
from both signs of the polynomial. The order topology is that of the reals.
-/

namespace FirstLimit

/-- Every accumulation point lies at or above the two-variable measure. -/
theorem rho_le_of_mem_derivedSet {x : ℝ} (hx : x ∈ derivedSet spectrum) : rho ≤ x :=
  lower_bound_of_torsion_specialization
    (torsion_specialization_of_finite_relations Manuscript.D26.finite_relation_bound) hx

/-- The irreducible Boyd conjecture. Both attainment and minimality
are unconditional. -/
theorem first_limit : IsLeast (derivedSet spectrum) rho :=
  ⟨rho_mem_derivedSet, fun _ hx => rho_le_of_mem_derivedSet hx⟩

/-- The same result phrased using punctured neighborhoods and the
leading coefficient times the product over complex roots with multiplicity. -/
theorem first_limit_by_roots :
    clusterByRoots rho ∧ ∀ x : ℝ, clusterByRoots x → rho ≤ x :=
  statement_check.mp first_limit

end FirstLimit
