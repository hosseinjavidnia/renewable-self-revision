import RenewableSelfRevision.HistoricalFieldClosure.Marks

/-! Continuity in elapsed time and initial profile simultaneously.
The autonomous reference can be a whole heat solution or the constant steady profile. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

structure Background (X : Type*) [TopologicalSpace X] where
  step : ℝ → X → X
  joint : Continuous (Function.uncurry step)
  zero : ∀ x, step 0 x = x
  law : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, step s (step t x) = step (s+t) x

def fixed (X : Type*) [TopologicalSpace X] : Background X where
  step _ x := x
  joint := continuous_snd
  zero _ := rfl
  law _ _ _ _ _ := rfl

namespace Heat
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : Heat K) (β : ℝ) (g : Profile K)

theorem flow_joint : Continuous (fun z : ℝ × Profile K => P.flow β g (max z.1 0) z.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let F (z : ℝ × Profile K) := P.flow β g (max z.1 0) z.2
  let G (z : ℝ × Profile K) := P.flow β g (max z.1 0) p.2
  have ht : Continuous (fun z : ℝ × Profile K => max z.1 0) := by fun_prop
  have hg : Continuous G := (P.flow_cont β g p.2).comp ht
  have hu : Continuous (fun z : ℝ × Profile K => exp (-β * max z.1 0) * ‖z.2-p.2‖) :=
    (continuous_const.mul ht).rexp.mul (continuous_snd.sub continuous_const).norm
  have hzero : Tendsto (fun z => ‖F z - G z‖) (𝓝 p) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun z => norm_nonneg _) (fun z => P.stability β g (le_max_right z.1 0) z.2 p.2)
    simpa [ContinuousAt] using hu.continuousAt (x:=p)
  have he := (tendsto_zero_iff_norm_tendsto_zero.mpr hzero).add (hg.continuousAt (x:=p))
  simpa only [zero_add,sub_add_cancel] using he

def background : Background (Profile K) where
  step t x := P.flow β g (max t 0) x
  joint := P.flow_joint β g
  zero _ := by simp
  law s t hs ht x := by
    rw [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht),P.flow_comp β g hs ht]

end Heat
end RenewableSelfRevision.HistoricalFieldClosure
