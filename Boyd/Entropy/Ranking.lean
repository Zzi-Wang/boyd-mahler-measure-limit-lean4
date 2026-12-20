module

public import Boyd.Entropy.Shifts
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Real Finset Filter
noncomputable section
namespace Manuscript.D23

/- Draft 23, lines 78–85. Zero padding is implicit: a prefix may have
fewer than k entries only when all omitted masses are zero. -/
variable {Γ : Type*}

def Ranked (a : Γ → ℝ) (k : ℕ) (S : Finset Γ) :=
  S.card ≤ k ∧ ∀ x ∉ S, 0 < a x → S.card = k ∧ ∀ y ∈ S, a x ≤ a y

theorem next_rank {a : Γ → ℝ} (ha : Summable a) (k : ℕ) (S : Finset Γ)
    (hs : Ranked a k S) : ∃ T : Finset Γ, S ⊆ T ∧ Ranked a (k+1) T := by
  classical
  by_cases h : ∃ x ∉ S, 0 < a x
  · obtain ⟨x,hx,hpos⟩ := h
    have hf := eventually_cofinite.mp (ha.tendsto_cofinite_zero.eventually (Iio_mem_nhds hpos))
    let B := hf.toFinset \ S
    have hb (u : Γ) : u ∈ B ↔ a x ≤ a u ∧ u ∉ S := by
      simp [B,not_lt]
    obtain ⟨z,hz,hzmax⟩ := exists_max_image B a ⟨x,(hb x).mpr ⟨le_rfl,hx⟩⟩
    have hzz := (hb z).mp hz
    have hw := (hs.2 x hx hpos).1
    refine ⟨insert z S,subset_insert _ _,?_,fun u hu hpu => ⟨?_,?_⟩⟩
    · rw [card_insert_of_notMem hzz.2,hw]
    · rw [card_insert_of_notMem hzz.2,hw]
    intro y hy
    have hout : u ∉ S := fun hh => hu (mem_insert_of_mem hh)
    rcases mem_insert.mp hy with rfl|hhy
    · rcases le_total (a u) (a x) with hle|hle
      · exact hle.trans hzz.1
      · exact hzmax u ((hb u).mpr ⟨hle,hout⟩)
    exact (hs.2 u hout hpu).2 y hhy
  · exact ⟨S,Subset.rfl,hs.1.trans (Nat.le_succ _),fun x hx hp => (h ⟨x,hx,hp⟩).elim⟩

theorem ranking {a : Γ → ℝ} (ha : Summable a) :
    ∃ T : ℕ → Finset Γ, Monotone T ∧ ∀ n, Ranked a n (T n) := by
  classical
  let F (k : ℕ) (s : {S : Finset Γ // Ranked a k S}) :
      {T : Finset Γ // Ranked a (k+1) T} :=
    ⟨(next_rank ha k s.val s.property).choose,(next_rank ha k s.val s.property).choose_spec.2⟩
  let T (k : ℕ) : {S : Finset Γ // Ranked a k S} :=
    Nat.rec (motive:=fun n => {S : Finset Γ // Ranked a n S})
      ⟨∅,by simp [Ranked]⟩ F k
  refine ⟨fun k => (T k).val,monotone_nat_of_le_succ ?_,fun k => (T k).property⟩
  intro k
  exact (next_rank ha k (T k).val (T k).property).choose_spec.1

theorem ranked_tail {a : Γ → ℝ} (ha : Summable a) (hp : ∀ x, 0 ≤ a x)
    {K : ℝ} (hK : ∑' x, a x ≤ K) {k : ℕ} (hk : 0 < k)
    {S : Finset Γ} (hs : Ranked a k S) {x : Γ} (hx : x ∉ S) :
    a x ≤ K/k := by
  rw [le_div_iff₀ (by positivity)]
  rcases (hp x).eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact (tsum_nonneg hp).trans hK
  obtain ⟨hc,hm⟩ := hs.2 x hx he
  have hle := (sum_le_sum (s:=S) hm).trans ((ha.sum_le_tsum S fun y _ => hp y).trans hK)
  simpa only [sum_const,nsmul_eq_mul,hc,mul_comm] using hle

end Manuscript.D23
