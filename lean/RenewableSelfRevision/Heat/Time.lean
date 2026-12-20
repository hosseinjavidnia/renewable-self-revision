import RenewableSelfRevision.Heat.Formula
import RenewableSelfRevision.Heat.Regular
import RenewableSelfRevision.RobinPass.Endpoint

/-! Identify the scalar time curve with actual survival events. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener RobinPass MeasureTheory Filter Topology Set
open scoped NNReal
variable {v τ s t x : ℝ}

def R (v : ℝ) := Real.sqrt v • X

theorem variance_eq (hv : 0 < v) : variance (R v) L = v :=
  (scalar_variance _).trans (Real.sq_sqrt hv.le)

theorem scalar_u (hv : 0 < v) (ht : 0 < τ) (hx : x ∈ Icc 0 1) :
    u v τ x = survival (R v) L τ x := by
  have he := survival_eq (R v) L (by rwa [variance_eq hv]) ht hx.1 hx.2
  rwa [variance_eq hv,eq_comm] at he

theorem u_full (hv : 0 < v) (ht : 0 < τ) :
    u v τ 0 = Upper.fullMass (R v) (Service.box Unit) L 0 τ := by
  rw [scalar_u hv ht (left_mem_Icc.mpr zero_le_one),
    Service.zero_mass _ _ Service.box_geometry.compact.isClosed ht.le]
  rfl

theorem u_pos (hv : 0 < v) (ht : 0 < τ) : 0 < u v τ 0 := by
  rw [u_full hv ht]
  have hg := Service.box_geometry (κ:=Unit)
  exact Upper.full_pos _ _ _ _ hg.down hg.nn hg.compact.isClosed hg.pos hg.box ht.le

theorem u_lt_one (hv : 0 < v) (ht : 0 < τ) : u v τ 0 < 1 := by
  have hp := mul_pos hv ht
  rw [u_time,← one_mul (v*τ)]
  have he : u 1 (1*(v*τ)) 0 = u (v*τ) 1 0 := by
    conv_rhs => rw [u_time]
    rw [mul_one,one_mul]
  rw [he,u_full hp one_pos]
  have hg := Service.box_geometry (κ:=Unit)
  have he' : 0 < variance (R (v*τ)) L := by rwa [variance_eq hp]
  exact Upper.unit_strict _ _ _ hg.compact.isClosed () (fun y hy => hg.cap y hy ()) he'

theorem u_submul (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) :
    u v (s+t) 0 ≤ u v s 0 * u v t 0 := by
  rw [u_full hv (add_pos hs ht),u_full hv hs,u_full hv ht]
  have hg := Service.box_geometry (κ:=Unit)
  exact Coefficient.sectionSup_submul _ _ _ (Upper.region_down _ hg.down)
    (Upper.region_nonneg _ hg.nn) (Upper.region_closed _ hg.compact.isClosed) hs.le ht.le

theorem time_strict (hv : 0 < v) : StrictAntiOn (fun t => u v t 0) (Ioi 0) := by
  intro s hs t _ h
  have ht := sub_pos.mpr h
  have he := u_submul hv hs ht
  rw [add_sub_cancel] at he
  exact he.trans_lt (mul_lt_of_lt_one_right (u_pos hv hs) (u_lt_one hv ht))

def live (v t x : ℝ) := admissible (R v) t 1 x univ

theorem live_measurable (v x : ℝ) (ht : 0 ≤ t) : MeasurableSet (live v t x) :=
  admissible_measurable _ _ ht MeasurableSet.univ

theorem u_live (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    u v t x = (law L).real (live v t x) := by
  have he : live v t x = Join.centered t ⁻¹' cap (R v) t x 1 := by
    ext z
    constructor
    · intro h p
      rw [← position_window]
      exact h.1 _ p.property
    · intro h
      refine ⟨fun y hy => ?_,mem_univ _⟩
      exact (position_window (R v) x z (⟨y,hy⟩ : Time t)).trans_le (h _)
  rw [scalar_u hv ht hx,survival,← cap_eq,he,Measure.real,Measure.real,
    ← (Join.centered_law L t).map_eq,Measure.map_apply (Join.centered_measurable t)
      (cap_closed _ _ _ _).measurableSet]

theorem time_anti (hv : 0 < v) (hx : x ∈ Icc 0 1) :
    AntitoneOn (fun t => u v t x) (Ioi 0) := by
  intro s hs t ht h
  dsimp only
  rw [u_live hv ht hx,u_live hv hs hx]
  exact measureReal_mono fun _ hu => ⟨fun r hr => hu.1 r ⟨hr.1,hr.2.trans h⟩,mem_univ _⟩

end RenewableSelfRevision.Heat
