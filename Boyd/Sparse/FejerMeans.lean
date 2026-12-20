module

public import Boyd.Sparse.FejerBoxes

@[expose] public section

open UnitAddTorus MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Manuscript.D23
variable {s : ℕ}

theorem cf_smul (F : Trig s) (a : ℂ) (i : Index s) :
    cf (a • F) i = a * cf F i := cf_const_mul _ _ _

def meanLin (B : Finset (Index s)) : Trig s →ₗ[ℂ] Trig s where
  toFun := meanOp B
  map_add' F G := by
    ext x
    simp only [meanOp,cf_add,add_apply,smul_apply,_root_.sum_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_add]
  map_smul' a F := by
    simp only [meanOp,cf_smul,mul_smul,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

theorem fejer_tendsto (F : Trig s) :
    Tendsto (fun n => meanOp (cube s n) F) atTop (𝓝 F) := by
  let L := fun n => meanLin (cube s n)
  let S := Submodule.span ℂ (Set.range (mFourier (d:=Fin s)))
  have base (G : Trig s) (h : G ∈ S) : Tendsto (fun n => L n G) atTop (𝓝 G) := by
    induction h using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨m,rfl⟩ := hG
      exact cube_char (toLex m)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul a x _ hx => simpa only [map_smul] using hx.const_smul a
  have hd : F ∈ closure (S:Set (Trig s)) := by
    rw [← Submodule.topologicalClosure_coe]
    unfold S
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  change Tendsto (fun n => L n F) atTop (𝓝 F)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨G,hG,hfg⟩ := Metric.mem_closure_iff.mp hd (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (base G hG) (ε/3) (by positivity)] with n hn
  have hle : dist (L n F) (L n G) ≤ dist F G := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact mean_contraction (cube_pos _ _) _
  linarith [dist_triangle (L n F) (L n G) G,dist_triangle (L n F) G F,dist_comm F G]

theorem cf_sum {ι : Type*} (B : Finset ι) (G : ι → Trig s) (i : Index s) :
    cf (∑ m ∈ B, G m) i = ∑ m ∈ B, cf (G m) i := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [cf_def]
  | @insert a B ha ih => rw [sum_insert ha,sum_insert ha,cf_add,ih]

theorem mean_preserves {B : Finset (Index s)} (hb : B.Nonempty) (F : Trig s) :
    cf (meanOp B F) 0 = cf F 0 := by
  rw [meanOp,cf_smul,cf_sum]
  have h (i : Index s) (hi : i ∈ B) :
      cf (∑ j ∈ B, cf F (i-j) • charF (i-j)) 0 = cf F 0 := by
    rw [cf_sum,sum_eq_single_of_mem i hi,sub_self,cf_smul,cf_char,ite_eq_left rfl,mul_one]
    intro j _ hne
    rw [cf_smul,cf_char,ite_eq_right,mul_zero]
    exact (sub_ne_zero.mpr (Ne.symm hne)).symm
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀]
  exact_mod_cast (card_pos.mpr hb).ne'

end Manuscript.D23
