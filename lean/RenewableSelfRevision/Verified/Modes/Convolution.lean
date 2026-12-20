import RenewableSelfRevision.Verified.Modes.Process
/-! The literal formula of Section 63, all times on one path. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Finset
variable (m : Mode)

def kernel (t : ℝ≥0) (u : ℝ) := exp (-m.a * ((t:ℝ)-u))

def convolution (w : Path) (t : ℝ≥0) :=
  m.σ * (w t - m.a * ∫ x in (0:ℝ)..(t:ℝ), kernel m t x * w x.toNNReal)

def integral (s t : ℝ≥0) (w : Path) := m.c t * delta m s t w

theorem weight_kernel (t : ℝ≥0) (u : ℝ) :
    m.c t * weight m u = m.σ * kernel m t u := by
  rw [weight,kernel,Mode.c,mul_left_comm,← exp_add]
  congr 2
  ring

theorem identity (w : Path) (t : ℝ≥0) :
    integral m 0 t w = convolution m w t - m.c t * (m.σ * w 0) := by
  have e : m.c t * (∫ x in (0:ℝ)..(t:ℝ), slope m x * w x.toNNReal) =
      (m.σ*m.a) * ∫ x in (0:ℝ)..(t:ℝ), kernel m t x * w x.toNNReal := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [slope]
    linear_combination (m.a * w x.toNNReal) * weight_kernel m t x
  simp only [integral,delta,X,parts,NNReal.coe_zero,Real.toNNReal_coe,Real.toNNReal_zero,
    mul_sub,← mul_assoc,weight_kernel]
  simp only [kernel,sub_self,mul_zero,exp_zero,sub_zero,mul_one]
  rw [convolution]
  unfold kernel at e
  unfold kernel
  unfold Mode.c at *
  linear_combination -e

theorem weighted_limit (w : Path) (s t : ℝ≥0) (r : ℕ → ℕ → ℝ)
    (hr : ∀ n, Monotone (r n)) (h0 : ∀ n, r n 0 = (s:ℝ))
    (h1 : ∀ n ≥ 1, r n n = (t:ℝ))
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < n, r n (k+1) - r n k < δ) :
    Tendsto (fun n => ∑ k ∈ range n, (m.σ * kernel m t (r n k)) *
      (w (r n (k+1)).toNNReal - w (r n k).toNNReal)) atTop (𝓝 (integral m s t w)) := by
  have h := limit_left (derivative m) (continuous_slope m)
    (show Continuous (fun x : ℝ => w x.toNNReal) by fun_prop) r hr h0 h1 hmesh
  refine ((tendsto_const_nhds (x:=m.c t)).mul h).congr' (Eventually.of_forall fun n => ?_)
  rw [left,mul_sum]
  exact sum_congr rfl fun k _ => by rw [← mul_assoc,weight_kernel]

theorem term_eq (w : Path) (t : ℝ≥0) :
    Noise.term m (driver m w) t = integral m 0 t w := by
  have e := driver_clock m w 0 t
  rw [clock_zero,driver_zero,sub_zero] at e
  rw [Noise.term,Real.toNNReal_coe,e]
  rfl

theorem physical (w : Path) (hw : w 0 = 0) (t : ℝ≥0) :
    Noise.term m (driver m w) t = convolution m w t := by
  rw [term_eq,identity,hw,mul_zero,mul_zero,sub_zero]

theorem restart (w : Path) (s h : ℝ≥0) :
    integral m s (s+h) w = convolution m (Wiener.after s w) h := by
  have e : m.c (s+h) * exp (m.a*s) = m.c h := by
    rw [Mode.c,Mode.c,← exp_add,NNReal.coe_add]
    congr 1
    ring
  have hz : Wiener.after s w 0 = 0 := by simp [Wiener.after]
  rw [integral,shift,← mul_assoc,e,← physical m _ hz h,term_eq]
  rfl

theorem segment (w : Path) (c y : ℝ) (s h : ℝ≥0) :
    Noise.move m c (driver m w) s (s+h : ℝ≥0) y =
      m.c h * (y+c/m.a) - c/m.a + convolution m (Wiener.after s w) h := by
  rw [Noise.move_formula,Real.toNNReal_coe,Real.toNNReal_coe,driver_clock,← restart,
    NNReal.coe_add,add_sub_cancel_left]
  rfl

end RenewableSelfRevision.Modes

