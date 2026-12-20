import RenewableSelfRevision.Leak.Optimum

/-! The terminal deficit pays for the driving increment, leakage and
spill. At the threshold the excess is nonnegative. It can vanish on a
positive-length window only on a single endpoint hyperplane. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical

def D := X.comp L
abbrev Noise := FullPath Unit

def terminal (ℓ : ℝ) {T : ℝ} (ht : 0 ≤ T) (x : Unit → ℝ) (w : Noise) :=
  flow (drain ℓ) x (restrictPath T w) (lastTime ht)

def change (T : ℝ) (w : Noise) := w T.toNNReal () - w 0 ()

def penalty (ℓ a : ℝ) {T : ℝ} (ht : 0 ≤ T) (x : Unit → ℝ) (w : Noise) :=
  terminal ℓ ht x w () - x () - change T w - ℓ*(1-a)*T

variable {ℓ a T : ℝ} {w : Noise} {x : Unit → ℝ}
  (ht : 0 ≤ T) (hl : 0 ≤ ℓ)
include ht hl

theorem reflected_cost :
    (∫ t in (0:ℝ)..T, ℓ * (1-extend (flow (drain ℓ) x (restrictPath T w)) t ())) ≤
      terminal ℓ ht x w () - x () - change T w := by
  let v := restrictPath T w
  let y := flow (drain ℓ) x v
  let t := lastTime ht
  have he := ((reflect_le x (center v + integ (drain ℓ) y) t () (y t ())).mp
    (congrArg (fun z : Path Unit T => z t ()) (flow_eq x v (drain_lip hl))).symm.le).1
  change x () + (center (restrictPath T w) t () + integ (drain ℓ) y t ()) ≤ y t () at he
  rw [window_diff,Pi.sub_apply,integ_apply _ _ (drain_lip hl).continuous] at he
  have hc := (drain_lip hl).continuous.comp (extend y).continuous
  have hi := coordinate.intervalIntegral_comp_comm
    (hc.intervalIntegrable (0:ℝ) T (μ:=volume))
  change (∫ s in (0:ℝ)..T, coordinate (drain ℓ (extend y s))) ≤ y t () - x () -
    (w t.val.toNNReal () - w 0 ())
  simp only [Function.comp_apply] at hi
  rw [hi]
  change x () + (w t.val.toNNReal () - w 0 () +
      coordinate (∫ s in (0:ℝ)..T, drain ℓ (extend y s))) ≤ y t () at he
  linarith

omit ht in
theorem baseline (hw : w ∈ event (drain ℓ) (box a) T x) :
    ∀ s ∈ Icc 0 T, ℓ*(1-a) ≤ ℓ*(1-extend (flow (drain ℓ) x (restrictPath T w)) s ()) := by
  intro s hs
  rw [extend_mem _ s hs]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((hw ⟨s,hs⟩).2 ()) _) hl

theorem penalty_nn (hw : w ∈ event (drain ℓ) (box a) T x) : 0 ≤ penalty ℓ a ht x w := by
  let y := flow (drain ℓ) x (restrictPath T w)
  have hc : Continuous (fun s => ℓ*(1-extend y s ())) := by fun_prop
  have he := intervalIntegral.integral_mono_on (μ:=volume) ht (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (baseline hl hw)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at he
  exact sub_nonneg.mpr (he.trans (reflected_cost ht hl))

omit ht hl in
theorem penalty_pos (ht : 0 < T) (hl : 0 < ℓ) (hx : 0 ≤ x)
    (hw : w ∈ event (drain ℓ) (box a) T x) (hn : change T w ≠ -(ℓ*(1-a)*T)) :
    0 < penalty ℓ a ht.le x w := by
  let y := flow (drain ℓ) x (restrictPath T w)
  have hc : Continuous (fun s => ℓ*(1-extend y s ())) := by fun_prop
  by_contra! h
  have hu : ∀ s : Time T, y s () = a := by
    intro s
    by_contra hne
    have hh : y s () < a := lt_of_le_of_ne ((hw s).2 ()) hne
    have he := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht (continuous_const.continuousOn) hc.continuousOn
      (fun r hr => baseline hl.le hw r ⟨hr.1.le,hr.2⟩)
      ⟨s.val,s.property,by rw [extend_mem _ _ s.property]; exact mul_lt_mul_of_pos_left (sub_lt_sub_left hh _) hl⟩
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at he
    exact (lt_of_lt_of_le he (reflected_cost ht.le hl.le)).not_ge (sub_nonpos.mp h)
  have h0 := hu ⟨0,le_rfl,ht.le⟩
  have hs : terminal ℓ ht.le x w () = a := hu _
  change flow _ x _ _ () = _ at h0
  rw [flow_start _ _ (drain_lip hl.le) ht.le hx] at h0
  have he := penalty_nn ht.le hl.le hw
  unfold penalty at h he
  apply hn
  linarith

end RenewableSelfRevision.Leak
