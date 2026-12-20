import RenewableSelfRevision.TraceWalk.Word
import RenewableSelfRevision.Upper.Reflection

/-! Margins on all times. Moving the margin parameter itself is allowed. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Wiener Coefficient
variable (x : ι → ℝ) (T : ℝ)

def outside :=
  {p : ℝ × C(Time T,ι → ℝ) | ∀ t, Metric.infDist (reflectionAt x p.2 t) G ≤ p.1}

def inside :=
  {p : ℝ × C(Time T,ι → ℝ) | ∃ d : ℝ, 0 < d ∧ p.1 < d ∧
    ∀ t, (fun i => reflectionAt x p.2 t i + d) ∈ G}

theorem outside_closed : IsClosed (outside G x T) := by
  rw [outside,Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_le
    ((Metric.continuous_infDist_pt G).comp ((reflection_continuous x t).comp
      continuous_snd)) continuous_fst

theorem outside_zero (hc : IsClosed G) (hne : G.Nonempty) (w : C(Time T,ι → ℝ)) :
    (0,w) ∈ outside G x T ↔ w ∈ reflectedEvent T G x := by
  constructor
  · intro h t
    rw [← hc.closure_eq,Metric.mem_closure_iff_infDist_zero hne]
    exact le_antisymm (h t) Metric.infDist_nonneg
  · intro h t
    exact (Metric.infDist_zero_of_mem (h t)).le

omit [Fintype ι] in
theorem reflection_nn (w : C(Time T,ι → ℝ)) (t : Time T) : 0 ≤ reflectionAt x w t :=
  fun i => reflected_nonneg (prefix_bounded w t i) ⟨⟨t,Set.mem_Iic.mpr (le_refl t)⟩,rfl⟩ _

theorem inside_open (hd : Downward G) : IsOpen (inside G x T) := by
  apply Metric.isOpen_iff.mpr
  rintro p ⟨d,h0,h1,h⟩
  let e := (d - max 0 p.1)/4
  have he : 0 < e := by
    exact div_pos (sub_pos.mpr (max_lt h0 h1)) (by norm_num)
  refine ⟨e,he,?_⟩
  intro q hq
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hq
  obtain ⟨hl,hr⟩ := hq
  rw [Real.dist_eq,abs_lt] at hl
  have hh : 0 < d - 2*e := by unfold e; linarith [le_max_left 0 p.1]
  refine ⟨d-2*e,hh,?_,fun t => hd _ (h t) _ ?_ ?_⟩
  · unfold e at *
    linarith [le_max_right 0 p.1]
  · exact fun i => add_nonneg (reflection_nn x T _ _ i) hh.le
  · intro i
    have hu := (reflection_lipschitz x t i).dist_le_mul q.2 p.2
    rw [Real.dist_eq,abs_le] at hu
    norm_num at hu
    linarith only [hr,hu.2]

omit [Fintype ι] in
theorem inside_sub (hd : Downward G) {d : ℝ} {w : C(Time T,ι → ℝ)}
    (h : (d,w) ∈ inside G x T) : w ∈ reflectedEvent T G x := by
  obtain ⟨r,hr,_,h⟩ := h
  exact fun t => hd _ (h t) _ (reflection_nn x T w t) fun _ => le_add_of_nonneg_right hr.le

end RenewableSelfRevision.TraceWalk
