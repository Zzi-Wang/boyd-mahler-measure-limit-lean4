module

public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Selmer
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# The spectrum and the two-variable Mahler measure
-/

open Polynomial Filter Set Topology Real
open scoped Polynomial
noncomputable section
namespace FirstLimit

/- The irreducible nonreciprocal version only. No monic or degree cutoff. -/
def eligible (P : ℤ[X]) : Prop :=
  Irreducible P ∧ P.coeff 0 ≠ 0 ∧ P.reverse ≠ P ∧ P.reverse ≠ -P

def M (P : ℤ[X]) : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure

theorem root_formula (P : ℤ[X]) :
    M P = let F := P.map (Int.castRingHom ℂ)
          ‖F.leadingCoeff‖ * (F.roots.map (fun a ↦ max 1 ‖a‖)).prod :=
  mahlerMeasure_eq_leadingCoeff_mul_prod_roots _

def spectrum : Set ℝ := {x | ∃ P, eligible P ∧ M P = x}

/-- The actual iterated logarithmic torus integral for 1 + x + y. -/
def rho : ℝ := exp (circleAverage (fun x : ℂ =>
  circleAverage (fun y : ℂ => log ‖1 + x + y‖) 0 1) 0 1)

theorem rho_jensen :
    rho = exp (circleAverage (fun x : ℂ => posLog ‖1 + x‖) 0 1) := by
  have h (x : ℂ) : circleAverage (fun y : ℂ => log ‖1 + x + y‖) 0 1 =
      posLog ‖1 + x‖ := by
    simpa only [logMahlerMeasure_def, eval_add, eval_X, eval_C, add_comm (1 + x)]
      using logMahlerMeasure_X_add_C (1 + x)
  unfold rho
  simp_rw [h]

def FirstLimitStatement : Prop := IsLeast (derivedSet spectrum) rho

/-- A second statement with neither derived sets nor Mathlib's Mahler measure.
The condition uses the usual product over all complex roots, with multiplicity. -/
def clusterByRoots (x : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ P : ℤ[X], Irreducible P ∧ P.eval 0 ≠ 0 ∧ P.reverse ≠ P ∧ P.reverse ≠ -P ∧
      let F := P.map (Int.castRingHom ℂ)
      let m := ‖F.leadingCoeff‖ * (F.roots.map (fun z => max 1 ‖z‖)).prod
      0 < |m - x| ∧ |m - x| < ε

theorem cluster_iff (x : ℝ) : x ∈ derivedSet spectrum ↔ clusterByRoots x := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro h ε he
    obtain ⟨_,⟨hv,⟨p,⟨hi,h0,h1,h2⟩,rfl⟩⟩,hne⟩ := h _ (Metric.ball_mem_nhds x he)
    refine ⟨p,hi,by simpa only [coeff_zero_eq_eval_zero] using h0,h1,h2,?_⟩
    rw [Metric.mem_ball,Real.dist_eq] at hv
    have H : 0 < |M p - x| ∧ |M p - x| < ε := ⟨abs_pos.mpr (sub_ne_zero.mpr hne),hv⟩
    rw [root_formula] at H
    exact H
  · intro h U hU
    obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨p,hi,h0,h1,h2,hv⟩ := h ε he
    have H : 0 < |M p - x| ∧ |M p - x| < ε := by rw [root_formula]; exact hv
    exact ⟨M p,⟨hs (by rw [Metric.mem_ball,Real.dist_eq]; exact H.2),
      p,⟨hi,by simpa only [coeff_zero_eq_eval_zero] using h0,h1,h2⟩,rfl⟩,sub_ne_zero.mp (abs_pos.mp H.1)⟩

theorem statement_check : FirstLimitStatement ↔
    clusterByRoots rho ∧ ∀ x : ℝ, clusterByRoots x → rho ≤ x := by
  constructor
  · exact fun h => ⟨(cluster_iff _).mp h.1,fun x hx => h.2 ((cluster_iff x).mpr hx)⟩
  · exact fun h => ⟨(cluster_iff _).mpr h.1,fun x hx => h.2 x ((cluster_iff x).mp hx)⟩

end FirstLimit
